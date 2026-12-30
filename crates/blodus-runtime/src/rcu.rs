//! Epoch-based RCU hot-patching for dynamic native modules (Blueprint §3.4 & §4.1).

use std::ffi::c_void;
use std::marker::PhantomData;
use std::mem;
use std::path::Path;
use std::ptr;
use std::sync::atomic::{fence, AtomicBool, AtomicPtr, AtomicU64, Ordering};
use std::sync::Mutex;

use blodus_pal::{DynamicHandle, NativePal, PlatformHotPatch};

use crate::error::RuntimeError;

const SLOTS_PER_NODE: usize = 64;

struct EpochSlot {
    in_use: AtomicBool,
    epoch: AtomicU64,
}

impl EpochSlot {
    const fn new() -> Self {
        Self {
            in_use: AtomicBool::new(false),
            epoch: AtomicU64::new(0),
        }
    }
}

struct SlotNode {
    slots: [EpochSlot; SLOTS_PER_NODE],
    next: AtomicPtr<SlotNode>,
}

impl SlotNode {
    fn boxed_new() -> Box<Self> {
        Box::new(Self {
            slots: std::array::from_fn(|_| EpochSlot::new()),
            next: AtomicPtr::new(ptr::null_mut()),
        })
    }
}

/// Lock-free epoch tracker enforcing `∀ t ∈ Threads_active, e_t > retire_epoch`.
pub struct EpochTracker {
    global_epoch: AtomicU64,
    head: AtomicPtr<SlotNode>,
}

impl EpochTracker {
    /// Creates a new epoch tracker initialized at global epoch `1`.
    pub fn new() -> Self {
        let first = Box::into_raw(SlotNode::boxed_new());
        Self {
            global_epoch: AtomicU64::new(1),
            head: AtomicPtr::new(first),
        }
    }

    /// Registers the calling thread in a critical section pinned to the current global epoch.
    pub fn enter(&self) -> EpochGuard<'_> {
        let slot = self.acquire_slot();
        loop {
            let e1 = self.global_epoch.load(Ordering::Acquire);
            slot.epoch.store(e1, Ordering::SeqCst);
            let e2 = self.global_epoch.load(Ordering::SeqCst);
            if e1 == e2 {
                return EpochGuard { slot };
            }
        }
    }

    /// Advances the global epoch and returns the previous epoch (`e_retire`).
    pub fn advance_epoch(&self) -> u64 {
        self.global_epoch.fetch_add(1, Ordering::SeqCst)
    }

    /// Returns the current global epoch value.
    pub fn current_epoch(&self) -> u64 {
        self.global_epoch.load(Ordering::SeqCst)
    }

    /// Returns `true` iff global epoch and every active reader epoch strictly exceed `retire_epoch`.
    pub fn can_reclaim(&self, retire_epoch: u64) -> bool {
        if self.current_epoch() <= retire_epoch {
            return false;
        }
        let mut node_ptr = self.head.load(Ordering::Acquire);
        while !node_ptr.is_null() {
            // SAFETY: Nodes in the linked list stay allocated until `EpochTracker::drop`.
            let node = unsafe { &*node_ptr };
            for slot in &node.slots {
                if slot.in_use.load(Ordering::Acquire) {
                    let e_t = slot.epoch.load(Ordering::SeqCst);
                    if e_t == 0 || e_t <= retire_epoch {
                        return false;
                    }
                }
            }
            node_ptr = node.next.load(Ordering::Acquire);
        }
        true
    }

    fn acquire_slot(&self) -> &EpochSlot {
        let mut node_ptr = self.head.load(Ordering::Acquire);
        loop {
            // SAFETY: Nodes remain valid for `&self`.
            let node = unsafe { &*node_ptr };
            for slot in &node.slots {
                if slot
                    .in_use
                    .compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)
                    .is_ok()
                {
                    return slot;
                }
            }

            let next = node.next.load(Ordering::Acquire);
            if !next.is_null() {
                node_ptr = next;
                continue;
            }

            let new_node = Box::into_raw(SlotNode::boxed_new());
            match node.next.compare_exchange(
                ptr::null_mut(),
                new_node,
                Ordering::Release,
                Ordering::Acquire,
            ) {
                Ok(_) => {
                    node_ptr = new_node;
                }
                Err(existing) => {
                    // SAFETY: `new_node` was never published to any other thread.
                    unsafe {
                        drop(Box::from_raw(new_node));
                    }
                    node_ptr = existing;
                }
            }
        }
    }
}

impl Default for EpochTracker {
    fn default() -> Self {
        Self::new()
    }
}

impl Drop for EpochTracker {
    fn drop(&mut self) {
        let mut node_ptr = *self.head.get_mut();
        while !node_ptr.is_null() {
            // SAFETY: `&mut self` guarantees exclusive ownership of the entire list.
            let node = unsafe { Box::from_raw(node_ptr) };
            node_ptr = node.next.load(Ordering::Relaxed);
        }
    }
}

// SAFETY: `EpochTracker` owns its lock-free node list and exposes only atomic operations.
unsafe impl Send for EpochTracker {}
// SAFETY: Shared references perform only synchronized atomic operations and never free nodes.
unsafe impl Sync for EpochTracker {}

/// RAII guard pinning a reader thread to an epoch inside [`EpochTracker`].
pub struct EpochGuard<'a> {
    slot: &'a EpochSlot,
}

impl Drop for EpochGuard<'_> {
    fn drop(&mut self) {
        self.slot.epoch.store(0, Ordering::Release);
        self.slot.in_use.store(false, Ordering::Release);
    }
}

struct RetiredModule {
    retire_epoch: u64,
    handle: DynamicHandle,
}

/// Guard holding both an epoch pin and a resolved hot-patched function pointer.
pub struct PatchGuard<'a, F: Copy> {
    _epoch: EpochGuard<'a>,
    ptr: *const c_void,
    _marker: PhantomData<F>,
}

impl<F: Copy> PatchGuard<'_, F> {
    /// Returns the active symbol pinned for the lifetime of this guard.
    pub fn symbol(&self) -> F {
        let ptr = self.ptr;
        // SAFETY: `HotPatchSlot` verified `size_of::<F>() == size_of::<*const c_void>()`
        // and non-null address; the module handle cannot be unloaded while `_epoch` is live.
        unsafe { mem::transmute_copy::<*const c_void, F>(&ptr) }
    }
}

/// Atomically swappable native code slot backed by epoch-based RCU reclamation.
pub struct HotPatchSlot<F: Copy> {
    active_ptr: AtomicPtr<c_void>,
    active_handle: Mutex<Option<DynamicHandle>>,
    epoch: EpochTracker,
    retired: Mutex<Vec<RetiredModule>>,
    _marker: PhantomData<F>,
}

impl<F: Copy> HotPatchSlot<F> {
    /// Loads a native module and resolves `symbol` into a new hot-patch slot.
    ///
    /// # Safety
    /// The caller must guarantee that `symbol` in `path` has the exact ABI and signature of `F`.
    pub unsafe fn load<P: PlatformHotPatch>(
        pal: &P,
        path: &Path,
        symbol: &str,
    ) -> Result<Self, RuntimeError> {
        assert_eq!(
            mem::size_of::<F>(),
            mem::size_of::<*const c_void>(),
            "HotPatchSlot<F> requires pointer-sized function type F"
        );
        let handle = P::load_module(path)?;
        // SAFETY: Delegated to the caller of `HotPatchSlot::load`.
        let sym_ptr: *const c_void = unsafe { pal.resolve_symbol(&handle, symbol)? };
        if sym_ptr.is_null() {
            return Err(RuntimeError::NullSymbol(symbol.to_string()));
        }

        Ok(Self {
            active_ptr: AtomicPtr::new(sym_ptr.cast_mut()),
            active_handle: Mutex::new(Some(handle)),
            epoch: EpochTracker::new(),
            retired: Mutex::new(Vec::new()),
            _marker: PhantomData,
        })
    }

    /// Loads a native module using [`NativePal`].
    ///
    /// # Safety
    /// The caller must guarantee that `symbol` in `path` has the exact ABI and signature of `F`.
    pub unsafe fn load_native(path: &Path, symbol: &str) -> Result<Self, RuntimeError> {
        // SAFETY: Contract delegated to caller.
        unsafe { Self::load(&NativePal, path, symbol) }
    }

    /// Enters an RCU read section and returns a guard pinning the currently active symbol.
    pub fn read(&self) -> PatchGuard<'_, F> {
        let epoch_guard = self.epoch.enter();
        let ptr = self.active_ptr.load(Ordering::Acquire);
        PatchGuard {
            _epoch: epoch_guard,
            ptr,
            _marker: PhantomData,
        }
    }

    /// Loads `path`, atomically swaps the active symbol pointer, retires the old module,
    /// and attempts immediate reclamation of any eligible retired modules.
    ///
    /// # Safety
    /// The caller must guarantee that `symbol` in `path` has the exact ABI and signature of `F`.
    pub unsafe fn swap_module<P: PlatformHotPatch>(
        &self,
        pal: &P,
        path: &Path,
        symbol: &str,
    ) -> Result<(), RuntimeError> {
        let new_handle = P::load_module(path)?;
        // SAFETY: Delegated to the caller of `HotPatchSlot::swap_module`.
        let new_ptr: *const c_void = unsafe { pal.resolve_symbol(&new_handle, symbol)? };
        if new_ptr.is_null() {
            return Err(RuntimeError::NullSymbol(symbol.to_string()));
        }

        let mut active_guard = self
            .active_handle
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        let old_handle = active_guard.replace(new_handle);
        self.active_ptr.swap(new_ptr.cast_mut(), Ordering::Release);
        fence(Ordering::SeqCst);
        let retire_epoch = self.epoch.advance_epoch();
        drop(active_guard);

        if let Some(handle) = old_handle {
            let mut retired = self
                .retired
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            retired.push(RetiredModule {
                retire_epoch,
                handle,
            });
        }

        let _ = self.reclaim::<P>();
        Ok(())
    }

    /// Atomically swaps in a new native module using [`NativePal`].
    ///
    /// # Safety
    /// The caller must guarantee that `symbol` in `path` has the exact ABI and signature of `F`.
    pub unsafe fn swap_module_native(&self, path: &Path, symbol: &str) -> Result<(), RuntimeError> {
        // SAFETY: Contract delegated to caller.
        unsafe { Self::swap_module(self, &NativePal, path, symbol) }
    }

    /// Unloads all retired modules whose retirement epoch is strictly below all active readers.
    pub fn reclaim<P: PlatformHotPatch>(&self) -> Result<usize, RuntimeError> {
        let to_unload = {
            let mut retired = self
                .retired
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            let mut remaining = Vec::new();
            let mut ready = Vec::new();
            for item in retired.drain(..) {
                if self.epoch.can_reclaim(item.retire_epoch) {
                    ready.push(item.handle);
                } else {
                    remaining.push(item);
                }
            }
            *retired = remaining;
            ready
        };

        let mut unloaded = 0usize;
        let mut first_err = None;
        for handle in to_unload {
            match P::unload_module(handle) {
                Ok(()) => unloaded += 1,
                Err(err) => {
                    if first_err.is_none() {
                        first_err = Some(err);
                    }
                }
            }
        }

        if let Some(err) = first_err {
            return Err(err.into());
        }
        Ok(unloaded)
    }

    /// Reclaims eligible retired modules using [`NativePal`].
    pub fn reclaim_native(&self) -> Result<usize, RuntimeError> {
        self.reclaim::<NativePal>()
    }

    /// Returns the number of retired modules awaiting epoch reclamation.
    pub fn retired_count(&self) -> usize {
        self.retired
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
            .len()
    }

    /// Returns the current global epoch of this slot.
    pub fn current_epoch(&self) -> u64 {
        self.epoch.current_epoch()
    }
}

impl<F: Copy> Drop for HotPatchSlot<F> {
    fn drop(&mut self) {
        if let Ok(mut retired) = self.retired.lock() {
            retired.clear();
        }
        if let Ok(mut active) = self.active_handle.lock() {
            let _ = active.take();
        }
    }
}

// SAFETY: `HotPatchSlot` synchronizes writer swaps and retired queues with `Mutex`,
// and reader accesses are pinned via `EpochTracker` and `AtomicPtr`.
unsafe impl<F: Copy + Send> Send for HotPatchSlot<F> {}
// SAFETY: Shared references perform only lock-free RCU reads and mutex-guarded swaps/reclaims.
unsafe impl<F: Copy + Sync> Sync for HotPatchSlot<F> {}
