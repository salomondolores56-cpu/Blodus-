use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use blodus_runtime::{EcsWorld, SnapshotBuilder, ZeroLoadSnapshot, CACHE_LINE_BYTES};

const ENTITY_COUNT: usize = 100_000;

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Self {
        let seq = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "blodus_runtime_bench_{label}_{}_{}",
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
    let mut out = Vec::with_capacity(std::mem::size_of_val(values));
    for &v in values {
        out.extend_from_slice(&v.to_le_bytes());
    }
    out
}

#[test]
fn ecs_soa_100k_spawn_insert_and_tick_bench() {
    let mut world = EcsWorld::new();
    let mut entities = Vec::with_capacity(ENTITY_COUNT);

    let spawn_start = Instant::now();
    for i in 0..ENTITY_COUNT {
        let id = world.spawn();
        let base = i as f32;
        world.insert(id, Position { x: base, y: -base });
        world.insert(id, Velocity { dx: 1.5, dy: -0.5 });
        entities.push(id);
    }
    let spawn_elapsed = spawn_start.elapsed();
    let spawn_ms = spawn_elapsed.as_secs_f64() * 1000.0;
    let spawn_eps = ENTITY_COUNT as f64 / spawn_elapsed.as_secs_f64();

    assert_eq!(world.entity_count(), ENTITY_COUNT);
    assert_eq!(
        (world.column::<Position>().expect("pos column").as_ptr() as usize) % CACHE_LINE_BYTES,
        0,
        "Position SoA column must be 64-byte aligned"
    );
    assert_eq!(
        (world.column::<Velocity>().expect("vel column").as_ptr() as usize) % CACHE_LINE_BYTES,
        0,
        "Velocity SoA column must be 64-byte aligned"
    );

    let vel_slice: Vec<Velocity> = world
        .column::<Velocity>()
        .expect("vel column")
        .as_slice()
        .to_vec();
    let dt = 0.016f32;

    let tick_start = Instant::now();
    {
        let pos_slice = world
            .column_mut::<Position>()
            .expect("pos column")
            .as_mut_slice();
        assert_eq!(pos_slice.len(), ENTITY_COUNT);
        for (pos, vel) in pos_slice.iter_mut().zip(vel_slice.iter()) {
            pos.x += vel.dx * dt;
            pos.y += vel.dy * dt;
        }
        black_box(pos_slice.as_ptr());
    }
    let tick_elapsed = tick_start.elapsed();
    let tick_ms = tick_elapsed.as_secs_f64() * 1000.0;
    let tick_eps = ENTITY_COUNT as f64 / tick_elapsed.as_secs_f64();

    for &idx in &[0usize, 50_000, ENTITY_COUNT - 1] {
        let base = idx as f32;
        let p = world.get::<Position>(entities[idx]).expect("live entity");
        let expected_x = base + 1.5 * dt;
        let expected_y = -base - 0.5 * dt;
        assert!(
            (p.x - expected_x).abs() < 1e-3 && (p.y - expected_y).abs() < 1e-3,
            "unexpected position at {idx}: {p:?}"
        );
    }

    println!(
        "[BENCH] ECS SoA 100k spawn+insert: {spawn_ms:.3} ms ({spawn_eps:.0} entities/s, 64B aligned)"
    );
    println!("[BENCH] ECS SoA 100k tick update:  {tick_ms:.3} ms ({tick_eps:.0} entities/s)");
}

#[test]
fn zero_load_snapshot_100k_write_mmap_open_and_read_bench() {
    let dir = TempDirGuard::new("snapshot_100k");
    let path = dir.path().join("world_100k.bsnap");

    let pos_x: Vec<f32> = (0..ENTITY_COUNT).map(|i| i as f32 * 0.25).collect();
    let pos_y: Vec<f32> = (0..ENTITY_COUNT).map(|i| -(i as f32) * 0.5).collect();
    let vel_dx: Vec<f32> = vec![1.5f32; ENTITY_COUNT];
    let vel_dy: Vec<f32> = vec![-0.5f32; ENTITY_COUNT];

    let pos_x_bytes = f32_slice_to_bytes(&pos_x);
    let pos_y_bytes = f32_slice_to_bytes(&pos_y);
    let vel_dx_bytes = f32_slice_to_bytes(&vel_dx);
    let vel_dy_bytes = f32_slice_to_bytes(&vel_dy);

    let write_start = Instant::now();
    let mut builder = SnapshotBuilder::new(ENTITY_COUNT as u64);
    builder
        .add_column_bytes("pos_x", 4, ENTITY_COUNT, &pos_x_bytes)
        .expect("add pos_x")
        .add_column_bytes("pos_y", 4, ENTITY_COUNT, &pos_y_bytes)
        .expect("add pos_y")
        .add_column_bytes("vel_dx", 4, ENTITY_COUNT, &vel_dx_bytes)
        .expect("add vel_dx")
        .add_column_bytes("vel_dy", 4, ENTITY_COUNT, &vel_dy_bytes)
        .expect("add vel_dy")
        .write_to_path(&path)
        .expect("atomic write snapshot");
    let write_elapsed = write_start.elapsed();
    let write_ms = write_elapsed.as_secs_f64() * 1000.0;

    let file_size_bytes = fs::metadata(&path).expect("snapshot metadata").len();
    let file_size_kb = file_size_bytes as f64 / 1024.0;
    let file_size_mb = file_size_bytes as f64 / (1024.0 * 1024.0);

    let open_start = Instant::now();
    let snap = ZeroLoadSnapshot::open_native(&path, true).expect("mmap open snapshot");
    let open_elapsed = open_start.elapsed();
    let open_us = open_elapsed.as_secs_f64() * 1_000_000.0;
    let open_ms = open_elapsed.as_secs_f64() * 1000.0;

    assert_eq!(snap.entity_count(), ENTITY_COUNT as u64);
    assert_eq!(
        snap.column_names(),
        vec!["pos_x", "pos_y", "vel_dx", "vel_dy"]
    );

    let read_start = Instant::now();
    let mapped_x = snap.column_bytes("pos_x").expect("pos_x bytes");
    let mapped_y = snap.column_bytes("pos_y").expect("pos_y bytes");
    let mapped_dx = snap.column_bytes("vel_dx").expect("vel_dx bytes");
    let mapped_dy = snap.column_bytes("vel_dy").expect("vel_dy bytes");
    let mut checksum = 0u64;
    for chunk in mapped_x
        .as_chunks::<4>()
        .0
        .iter()
        .chain(mapped_y.as_chunks::<4>().0.iter())
        .chain(mapped_dx.as_chunks::<4>().0.iter())
        .chain(mapped_dy.as_chunks::<4>().0.iter())
    {
        checksum = checksum.wrapping_add(u32::from_le_bytes(*chunk) as u64);
    }
    black_box(checksum);
    let read_elapsed = read_start.elapsed();
    let read_us = read_elapsed.as_secs_f64() * 1_000_000.0;
    let read_ms = read_elapsed.as_secs_f64() * 1000.0;

    assert_eq!((mapped_x.as_ptr() as usize) % CACHE_LINE_BYTES, 0);
    assert_eq!((mapped_y.as_ptr() as usize) % CACHE_LINE_BYTES, 0);
    assert_eq!((mapped_dx.as_ptr() as usize) % CACHE_LINE_BYTES, 0);
    assert_eq!((mapped_dy.as_ptr() as usize) % CACHE_LINE_BYTES, 0);

    // Exact spot-check on first, middle, and last elements.
    for &idx in &[0usize, 50_000, ENTITY_COUNT - 1] {
        let off = idx * 4;
        let rx = f32::from_le_bytes([
            mapped_x[off],
            mapped_x[off + 1],
            mapped_x[off + 2],
            mapped_x[off + 3],
        ]);
        let ry = f32::from_le_bytes([
            mapped_y[off],
            mapped_y[off + 1],
            mapped_y[off + 2],
            mapped_y[off + 3],
        ]);
        assert_eq!(rx, pos_x[idx]);
        assert_eq!(ry, pos_y[idx]);
    }

    println!(
        "[BENCH] ZeroLoadSnapshot 100k size: {file_size_bytes} bytes ({file_size_kb:.2} KB / {file_size_mb:.3} MB)"
    );
    println!("[BENCH] ZeroLoadSnapshot 100k atomic write: {write_ms:.3} ms");
    println!("[BENCH] ZeroLoadSnapshot 100k mmap open:    {open_us:.1} us ({open_ms:.3} ms)");
    println!(
        "[BENCH] ZeroLoadSnapshot 100k zero-copy full scan (4 cols): {read_us:.1} us ({read_ms:.3} ms, checksum={checksum})"
    );
}
