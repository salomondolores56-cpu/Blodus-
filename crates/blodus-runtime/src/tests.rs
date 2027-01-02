use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Barrier};
use std::thread;

use blodus_pal::{NativePal, PlatformSystem};

use crate::entity::{EntityAllocator, EntityId};
use crate::error::RuntimeError;
use crate::rcu::{EpochTracker, HotPatchSlot};
use crate::snapshot::{RelativeOffset, SnapshotBuilder, ZeroLoadSnapshot, SNAPSHOT_HEADER_SIZE};
use crate::soa::{aligned_size, EcsWorld, CACHE_LINE_BYTES};
use crate::CRATE_NAME;

static TEST_DIR_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Self {
        let seq = TEST_DIR_COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "blodus_runtime_test_{label}_{}_{}",
            std::process::id(),
            seq
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[derive(Debug, Clone, Copy, PartialEq)]
struct Position {
    x: f32,
    y: f32,
}

#[derive(Debug, Clone, Copy, PartialEq)]
struct Velocity {
    dx: f32,
    dy: f32,
}

fn f32_slice_to_bytes(values: &[f32]) -> Vec<u8> {
    let mut out = Vec::with_capacity(values.len() * 4);
    for &v in values {
        out.extend_from_slice(&v.to_le_bytes());
    }
    out
}

fn bytes_to_f32_vec(bytes: &[u8]) -> Vec<f32> {
    bytes
        .as_chunks::<4>()
        .0
        .iter()
        .copied()
        .map(f32::from_le_bytes)
        .collect()
}

fn compile_cdylib(dir: &Path, name: &str, source: &str) -> PathBuf {
    let src_path = dir.join(format!("{name}.rs"));
    let ext = NativePal::dynamic_lib_extension();
    let out_path = dir.join(format!("{name}.{ext}"));
    fs::write(&src_path, source).expect("write cdylib source");

    let status = Command::new("rustc")
        .args([
            "--edition",
            "2021",
            "--crate-type",
            "cdylib",
            "-O",
            src_path.to_str().expect("utf-8 src path"),
            "-o",
            out_path.to_str().expect("utf-8 out path"),
        ])
        .status()
        .expect("invoke rustc to compile test cdylib");
    assert!(status.success(), "rustc failed compiling {name}");
    out_path
}

#[test]
fn identifies_crate() {
    assert_eq!(CRATE_NAME, "blodus-runtime");
}

#[test]
fn aligned_size_matches_blueprint_formula() {
    assert_eq!(aligned_size(0, 4), Some(0));
    assert_eq!(aligned_size(10, 0), Some(0));
    assert_eq!(aligned_size(1, 4), Some(64));
    assert_eq!(aligned_size(16, 4), Some(64));
    assert_eq!(aligned_size(17, 4), Some(128));
    assert_eq!(aligned_size(1_000_000, 8), Some(8_000_000));
    assert_eq!(aligned_size(usize::MAX, 2), None);
    assert_eq!(aligned_size(usize::MAX, 1), None);
}

#[test]
fn entity_id_packing_and_generational_safety() {
    let packed = EntityId::new(0x1234_5678, 0x9ABC_DEF0);
    assert_eq!(packed.index(), 0x1234_5678);
    assert_eq!(packed.generation(), 0x9ABC_DEF0);
    assert_eq!(packed.to_raw(), 0x9ABC_DEF0_1234_5678);
    assert_eq!(EntityId::from_raw(packed.to_raw()), packed);

    let mut alloc = EntityAllocator::new();
    let e0 = alloc.spawn();
    let e1 = alloc.spawn();
    assert_eq!(alloc.alive_count(), 2);
    assert_eq!(alloc.capacity(), 2);
    assert!(alloc.is_alive(e0));
    assert!(alloc.is_alive(e1));

    assert!(alloc.despawn(e0));
    assert!(!alloc.despawn(e0));
    assert!(!alloc.is_alive(e0));
    assert_eq!(alloc.alive_count(), 1);

    let e0_recycled = alloc.spawn();
    assert_eq!(e0_recycled.index(), e0.index());
    assert_eq!(e0_recycled.generation(), e0.generation() + 1);
    assert!(alloc.is_alive(e0_recycled));
    assert!(!alloc.is_alive(e0));
    assert_eq!(alloc.alive_count(), 2);
    assert_eq!(alloc.capacity(), 2);
}

#[test]
fn ecs_world_soa_alignment_and_mass_update() {
    let mut world = EcsWorld::new();
    let count = 10_000usize;
    let mut entities = Vec::with_capacity(count);

    for i in 0..count {
        let id = world.spawn();
        world.insert(
            id,
            Position {
                x: i as f32,
                y: 0.0,
            },
        );
        world.insert(id, Velocity { dx: 2.0, dy: -1.0 });
        entities.push(id);
    }

    assert_eq!(world.entity_count(), count);
    assert_eq!(
        (world.column::<Position>().expect("pos column").as_ptr() as usize) % CACHE_LINE_BYTES,
        0
    );
    assert_eq!(
        (world.column::<Velocity>().expect("vel column").as_ptr() as usize) % CACHE_LINE_BYTES,
        0
    );

    // Swap-remove a middle entity and verify survivors stay intact and stale ID is rejected.
    let removed = entities[5_000];
    let last = entities[count - 1];
    assert!(world.despawn(removed));
    assert!(!world.is_alive(removed));
    assert!(world.get::<Position>(removed).is_none());
    assert!(world.get::<Velocity>(removed).is_none());
    assert_eq!(world.entity_count(), count - 1);
    assert_eq!(
        world.get::<Position>(last),
        Some(&Position {
            x: (count - 1) as f32,
            y: 0.0,
        })
    );

    // Re-run dense update across all remaining entities.
    let vel_values: Vec<Velocity> = world
        .column::<Velocity>()
        .expect("vel col")
        .as_slice()
        .to_vec();
    let pos_slice = world
        .column_mut::<Position>()
        .expect("pos col")
        .as_mut_slice();
    assert_eq!(pos_slice.len(), vel_values.len());
    for (pos, vel) in pos_slice.iter_mut().zip(vel_values.iter()) {
        pos.x += vel.dx;
        pos.y += vel.dy;
    }

    assert_eq!(
        world.get::<Position>(entities[0]),
        Some(&Position { x: 2.0, y: -1.0 })
    );
    assert_eq!(
        world.get::<Position>(last),
        Some(&Position {
            x: (count - 1) as f32 + 2.0,
            y: -1.0,
        })
    );
}

#[test]
fn zero_load_snapshot_read_only_and_relative_pointers() {
    let dir = TempDirGuard::new("ro_snapshot");
    let path = dir.path().join("world.bsnap");

    let x_vals = [1.0f32, 2.5, -3.75, 42.0];
    let y_vals = [10.0f32, 20.0, 30.0, 40.0];
    let mut builder = SnapshotBuilder::new(x_vals.len() as u64);
    builder
        .add_column_bytes("pos_x", 4, x_vals.len(), &f32_slice_to_bytes(&x_vals))
        .expect("add pos_x")
        .add_column_bytes("pos_y", 4, y_vals.len(), &f32_slice_to_bytes(&y_vals))
        .expect("add pos_y")
        .write_to_path(&path)
        .expect("write snapshot");

    let snap = ZeroLoadSnapshot::open_native(&path, true).expect("open read-only");
    assert_eq!(snap.entity_count(), 4);
    assert_eq!(snap.column_names(), vec!["pos_x", "pos_y"]);

    let x_bytes = snap.column_bytes("pos_x").expect("pos_x bytes");
    let y_bytes = snap.column_bytes("pos_y").expect("pos_y bytes");
    assert_eq!((x_bytes.as_ptr() as usize) % CACHE_LINE_BYTES, 0);
    assert_eq!((y_bytes.as_ptr() as usize) % CACHE_LINE_BYTES, 0);
    assert_eq!(bytes_to_f32_vec(x_bytes), x_vals);
    assert_eq!(bytes_to_f32_vec(y_bytes), y_vals);

    assert!(matches!(
        snap.column_bytes("missing"),
        Err(RuntimeError::ColumnNotFound(_))
    ));

    // Verify RelativeOffset bounds checking directly.
    let buf = [0u8; 32];
    assert_eq!(
        RelativeOffset(8)
            .resolve_slice(&buf, 4)
            .expect("in bounds")
            .len(),
        4
    );
    assert!(matches!(
        RelativeOffset(-1).resolve_slice(&buf, 1),
        Err(RuntimeError::OutOfBounds(_))
    ));
    assert!(matches!(
        RelativeOffset(30).resolve_slice(&buf, 4),
        Err(RuntimeError::OutOfBounds(_))
    ));
}

#[test]
fn zero_load_snapshot_rw_mutation_flushes_to_disk() {
    let dir = TempDirGuard::new("rw_snapshot");
    let path = dir.path().join("mutable.bsnap");

    let initial = [1.0f32, 2.0, 3.0, 4.0];
    let mut builder = SnapshotBuilder::new(initial.len() as u64);
    builder
        .add_column_bytes("energy", 4, initial.len(), &f32_slice_to_bytes(&initial))
        .expect("add energy")
        .write_to_path(&path)
        .expect("write snapshot");

    {
        let mut snap = ZeroLoadSnapshot::open_native(&path, false).expect("open read-write");
        let bytes = snap.column_bytes_mut("energy").expect("mut energy");
        let updated = [99.0f32, 88.0, 77.0, 66.0];
        bytes.copy_from_slice(&f32_slice_to_bytes(&updated));
        snap.flush_native().expect("flush snapshot");
    }

    let reopened = ZeroLoadSnapshot::open_native(&path, true).expect("reopen read-only");
    assert_eq!(
        bytes_to_f32_vec(reopened.column_bytes("energy").expect("energy bytes")),
        vec![99.0, 88.0, 77.0, 66.0]
    );
}

#[test]
fn zero_load_snapshot_rejects_corrupt_header_and_oob() {
    let dir = TempDirGuard::new("corrupt_snapshot");

    // 1. Corrupt magic bytes
    let bad_magic_path = dir.path().join("bad_magic.bsnap");
    let mut builder = SnapshotBuilder::new(2);
    builder
        .add_column_bytes("c", 4, 2, &[0u8; 8])
        .expect("add col");
    let mut valid_bytes = builder.build_bytes().expect("build snapshot bytes");
    valid_bytes[0] = b'X';
    fs::write(&bad_magic_path, &valid_bytes).expect("write bad magic");
    assert!(matches!(
        ZeroLoadSnapshot::open_native(&bad_magic_path, true),
        Err(RuntimeError::InvalidSnapshot(_))
    ));

    // 2. Out-of-bounds directory data_offset
    let oob_path = dir.path().join("oob.bsnap");
    let mut oob_bytes = builder.build_bytes().expect("build snapshot bytes");
    let huge_offset = (oob_bytes.len() as i64) + 1024;
    oob_bytes[SNAPSHOT_HEADER_SIZE + 48..SNAPSHOT_HEADER_SIZE + 56]
        .copy_from_slice(&huge_offset.to_le_bytes());
    fs::write(&oob_path, &oob_bytes).expect("write oob snapshot");
    assert!(matches!(
        ZeroLoadSnapshot::open_native(&oob_path, true),
        Err(RuntimeError::OutOfBounds(_))
    ));

    // 3. Truncated file smaller than 64-byte header
    let short_path = dir.path().join("short.bsnap");
    fs::write(&short_path, b"BLODSNAP").expect("write short file");
    assert!(matches!(
        ZeroLoadSnapshot::open_native(&short_path, true),
        Err(RuntimeError::InvalidSnapshot(_))
    ));
}

#[test]
fn rcu_epoch_reclamation_waits_for_active_readers() {
    let tracker = Arc::new(EpochTracker::new());

    let guard = tracker.enter();
    let retire_epoch = tracker.advance_epoch();
    assert!(!tracker.can_reclaim(retire_epoch));
    drop(guard);
    assert!(tracker.can_reclaim(retire_epoch));

    // Multi-threaded reader stress confirming active pins block reclamation
    // and epoch progression remains safe across concurrent pin/unpin.
    const READER_COUNT: usize = 4;
    let stop = Arc::new(AtomicBool::new(false));
    let pinned_barrier = Arc::new(Barrier::new(READER_COUNT + 1));
    let release_barrier = Arc::new(Barrier::new(READER_COUNT + 1));
    let mut handles = Vec::new();
    for _ in 0..READER_COUNT {
        let t = Arc::clone(&tracker);
        let s = Arc::clone(&stop);
        let pinned = Arc::clone(&pinned_barrier);
        let release = Arc::clone(&release_barrier);
        handles.push(thread::spawn(move || {
            let mut pins = 0usize;
            {
                let _g = t.enter();
                pins += 1;
                pinned.wait();
                release.wait();
            }
            while !s.load(Ordering::Acquire) {
                let _g = t.enter();
                pins += 1;
            }
            assert!(pins > 0);
        }));
    }

    // All reader threads are now guaranteed to be started and actively pinned.
    pinned_barrier.wait();
    let active_retire = tracker.advance_epoch();
    assert!(!tracker.can_reclaim(active_retire));
    release_barrier.wait();

    let mut last_retire = active_retire;
    for _ in 0..100 {
        last_retire = tracker.advance_epoch();
        thread::yield_now();
    }
    stop.store(true, Ordering::Release);
    for h in handles {
        h.join().expect("reader thread finished");
    }

    assert!(tracker.can_reclaim(last_retire));
    assert!(tracker.current_epoch() > last_retire);
}

#[test]
fn hot_patch_swaps_real_native_cdylib_with_deferred_rcu_unload() {
    let dir = TempDirGuard::new("hot_patch_cdylib");
    let v1_path = compile_cdylib(
        dir.path(),
        "patch_v1",
        "#[no_mangle] pub extern \"C\" fn blodus_patch_eval(x: i32) -> i32 { x + 1 }",
    );
    let v2_path = compile_cdylib(
        dir.path(),
        "patch_v2",
        "#[no_mangle] pub extern \"C\" fn blodus_patch_eval(x: i32) -> i32 { x * 10 }",
    );

    type EvalFn = extern "C" fn(i32) -> i32;

    // SAFETY: Both compiled cdylibs export `extern "C" fn blodus_patch_eval(i32) -> i32`.
    let slot: HotPatchSlot<EvalFn> =
        unsafe { HotPatchSlot::load_native(&v1_path, "blodus_patch_eval") }
            .expect("load v1 cdylib");
    assert_eq!(slot.retired_count(), 0);

    let old_guard = slot.read();
    assert_eq!((old_guard.symbol())(5), 6);

    // Hot-swap while `old_guard` is actively pinned.
    unsafe { slot.swap_module_native(&v2_path, "blodus_patch_eval") }.expect("swap to v2 cdylib");

    // New readers see v2 immediately; v1 remains retired because `old_guard` is still active.
    let new_guard = slot.read();
    assert_eq!((new_guard.symbol())(5), 50);
    assert_eq!(slot.retired_count(), 1);
    assert_eq!((old_guard.symbol())(5), 6);

    // Release old reader; reclaim unloads v1.
    drop(old_guard);
    let unloaded = slot.reclaim_native().expect("reclaim v1");
    assert_eq!(unloaded, 1);
    assert_eq!(slot.retired_count(), 0);
    assert_eq!((new_guard.symbol())(7), 70);
}
