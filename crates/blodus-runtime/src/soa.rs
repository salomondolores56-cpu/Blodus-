//! 64-byte cache-line-aligned Structure-of-Arrays (SoA) storage and ECS world (Blueprint §3.3).

use std::alloc::{self, Layout};
use std::any::{Any, TypeId};
use std::collections::BTreeMap;
use std::fmt;
use std::mem;
use std::ptr::NonNull;
use std::slice;

use crate::entity::{EntityAllocator, EntityId};

/// Cache-line alignment in bytes used for SoA columns and snapshot payloads.
pub const CACHE_LINE_BYTES: usize = 64;

/// Computes `ceil(count * elem_size / 64) * 64` with checked arithmetic.
///
/// Returns `Some(0)` when `count * elem_size == 0`, and `None` on overflow.
pub fn aligned_size(count: usize, elem_size: usize) -> Option<usize> {
    let raw = count.checked_mul(elem_size)?;
    if raw == 0 {
        return Some(0);
    }
    let rem = raw % CACHE_LINE_BYTES;
    if rem == 0 {
        Some(raw)
    } else {
        raw.checked_add(CACHE_LINE_BYTES - rem)
    }
}

/// Contiguous heap-allocated column strictly aligned to [`CACHE_LINE_BYTES`] (64 bytes).
pub struct SoaColumn<T: Copy> {
    ptr: NonNull<T>,
    len: usize,
    capacity: usize,
    alloc_bytes: usize,
}

impl<T: Copy> SoaColumn<T> {
    /// Creates an empty column without performing a heap allocation.
    pub fn new() -> Self {
        assert!(
            mem::align_of::<T>() <= CACHE_LINE_BYTES,
            "SoaColumn element alignment must not exceed {CACHE_LINE_BYTES} bytes"
        );
        let capacity = if mem::size_of::<T>() == 0 {
            usize::MAX
        } else {
            0
        };
        Self {
            ptr: NonNull::dangling(),
            len: 0,
            capacity,
            alloc_bytes: 0,
        }
    }

    /// Creates an empty column pre-allocated to hold at least `capacity` elements.
    pub fn with_capacity(capacity: usize) -> Self {
        let mut column = Self::new();
        if capacity > 0 && mem::size_of::<T>() > 0 {
            column.realloc_for(capacity);
        }
        column
    }

    /// Appends `value` to the end of the column, growing capacity if required.
    pub fn push(&mut self, value: T) {
        if self.len == self.capacity {
            self.grow();
        }
        if mem::size_of::<T>() > 0 {
            // SAFETY: `self.len < self.capacity`, so `self.ptr.add(self.len)` is within
            // the allocated buffer and properly aligned for `T`.
            unsafe {
                self.ptr.as_ptr().add(self.len).write(value);
            }
        }
        self.len += 1;
    }

    /// Removes and returns the element at `index`, moving the last element into its place.
    ///
    /// # Panics
    /// Panics if `index >= self.len()`.
    pub fn swap_remove(&mut self, index: usize) -> T {
        assert!(
            index < self.len,
            "swap_remove index {index} out of bounds for len {}",
            self.len
        );
        let last = self.len - 1;
        self.len = last;
        if mem::size_of::<T>() == 0 {
            // SAFETY: ZSTs have no bytes; `ptr` is dangling and aligned.
            return unsafe { self.ptr.as_ptr().read() };
        }
        // SAFETY: `index <= last` were both initialized and in bounds of the allocation.
        unsafe {
            let base = self.ptr.as_ptr();
            let removed = base.add(index).read();
            if index != last {
                let tail = base.add(last).read();
                base.add(index).write(tail);
            }
            removed
        }
    }

    /// Returns a shared slice over all initialized elements.
    pub fn as_slice(&self) -> &[T] {
        // SAFETY: `self.ptr` is non-null, aligned, and initialized for `self.len` elements.
        unsafe { slice::from_raw_parts(self.ptr.as_ptr(), self.len) }
    }

    /// Returns an exclusive mutable slice over all initialized elements.
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        // SAFETY: `&mut self` grants exclusive access, and `self.len` elements are initialized.
        unsafe { slice::from_raw_parts_mut(self.ptr.as_ptr(), self.len) }
    }

    /// Returns a raw const pointer to the start of the column buffer.
    pub fn as_ptr(&self) -> *const T {
        self.ptr.as_ptr()
    }

    /// Returns the number of initialized elements in the column.
    pub fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` if the column contains no elements.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns the number of elements that fit without reallocating.
    pub fn capacity(&self) -> usize {
        self.capacity
    }

    fn grow(&mut self) {
        let elem_size = mem::size_of::<T>();
        assert!(elem_size > 0, "ZST column cannot run out of capacity");
        let min_elems = (CACHE_LINE_BYTES / elem_size).max(1);
        let new_cap = if self.capacity == 0 {
            min_elems
        } else {
            self.capacity
                .checked_mul(2)
                .expect("SoaColumn capacity overflow")
        };
        self.realloc_for(new_cap);
    }

    fn realloc_for(&mut self, requested_cap: usize) {
        let elem_size = mem::size_of::<T>();
        let new_bytes =
            aligned_size(requested_cap, elem_size).expect("SoaColumn byte size overflow");
        assert!(new_bytes > 0);
        let new_layout = Layout::from_size_align(new_bytes, CACHE_LINE_BYTES)
            .expect("invalid 64-byte aligned layout");

        // SAFETY: `new_bytes > 0` and `CACHE_LINE_BYTES` is a power of two. When
        // `self.alloc_bytes > 0`, `self.ptr` was allocated with `old_layout`.
        let raw_ptr = unsafe {
            if self.alloc_bytes == 0 {
                alloc::alloc_zeroed(new_layout)
            } else {
                let old_layout =
                    Layout::from_size_align_unchecked(self.alloc_bytes, CACHE_LINE_BYTES);
                alloc::realloc(self.ptr.as_ptr().cast::<u8>(), old_layout, new_bytes)
            }
        };

        let Some(non_null) = NonNull::new(raw_ptr.cast::<T>()) else {
            alloc::handle_alloc_error(new_layout);
        };

        self.ptr = non_null;
        self.alloc_bytes = new_bytes;
        self.capacity = new_bytes / elem_size;
    }
}

impl<T: Copy> Default for SoaColumn<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T: Copy + fmt::Debug> fmt::Debug for SoaColumn<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.as_slice()).finish()
    }
}

impl<T: Copy> Drop for SoaColumn<T> {
    fn drop(&mut self) {
        if mem::size_of::<T>() > 0 && self.alloc_bytes > 0 {
            // SAFETY: `self.ptr` was allocated with size `self.alloc_bytes` and alignment
            // `CACHE_LINE_BYTES`, and `T: Copy` implies no element destructors.
            unsafe {
                let layout = Layout::from_size_align_unchecked(self.alloc_bytes, CACHE_LINE_BYTES);
                alloc::dealloc(self.ptr.as_ptr().cast::<u8>(), layout);
            }
            self.alloc_bytes = 0;
        }
    }
}

// SAFETY: `SoaColumn<T>` exclusively owns its heap buffer; transferring ownership
// across threads is safe whenever `T: Send`.
unsafe impl<T: Copy + Send> Send for SoaColumn<T> {}

// SAFETY: `&SoaColumn<T>` only exposes shared references to elements, so sharing
// across threads is safe whenever `T: Sync`.
unsafe impl<T: Copy + Sync> Sync for SoaColumn<T> {}

/// Dense Structure-of-Arrays component storage indexed by sparse entity slots.
pub struct ComponentStorage<T: Copy> {
    dense: SoaColumn<T>,
    dense_entities: Vec<EntityId>,
    sparse: Vec<Option<usize>>,
}

impl<T: Copy> ComponentStorage<T> {
    /// Creates an empty component storage.
    pub fn new() -> Self {
        Self {
            dense: SoaColumn::new(),
            dense_entities: Vec::new(),
            sparse: Vec::new(),
        }
    }

    /// Inserts or replaces the component value for `id`.
    ///
    /// Returns the previous component value if `id` already had one with the same generation.
    pub fn insert(&mut self, id: EntityId, value: T) -> Option<T> {
        let slot = id.index() as usize;
        if let Some(&Some(dense_idx)) = self.sparse.get(slot) {
            if self.dense_entities[dense_idx] == id {
                let entry = &mut self.dense.as_mut_slice()[dense_idx];
                return Some(mem::replace(entry, value));
            }
            self.dense_entities[dense_idx] = id;
            self.dense.as_mut_slice()[dense_idx] = value;
            return None;
        }

        if slot >= self.sparse.len() {
            self.sparse.resize(slot + 1, None);
        }
        let dense_idx = self.dense.len();
        self.dense.push(value);
        self.dense_entities.push(id);
        self.sparse[slot] = Some(dense_idx);
        None
    }

    /// Returns a shared reference to the component attached to `id`, if present.
    pub fn get(&self, id: EntityId) -> Option<&T> {
        let slot = id.index() as usize;
        let dense_idx = (*self.sparse.get(slot)?)?;
        if self.dense_entities[dense_idx] != id {
            return None;
        }
        Some(&self.dense.as_slice()[dense_idx])
    }

    /// Returns a mutable reference to the component attached to `id`, if present.
    pub fn get_mut(&mut self, id: EntityId) -> Option<&mut T> {
        let slot = id.index() as usize;
        let dense_idx = (*self.sparse.get(slot)?)?;
        if self.dense_entities[dense_idx] != id {
            return None;
        }
        Some(&mut self.dense.as_mut_slice()[dense_idx])
    }

    /// Removes and returns the component attached to `id` via O(1) swap-remove.
    pub fn remove(&mut self, id: EntityId) -> Option<T> {
        let slot = id.index() as usize;
        let dense_idx = (*self.sparse.get(slot)?)?;
        if self.dense_entities[dense_idx] != id {
            return None;
        }

        self.sparse[slot] = None;
        let removed = self.dense.swap_remove(dense_idx);
        self.dense_entities.swap_remove(dense_idx);

        if dense_idx < self.dense_entities.len() {
            let moved_entity = self.dense_entities[dense_idx];
            self.sparse[moved_entity.index() as usize] = Some(dense_idx);
        }
        Some(removed)
    }

    /// Returns the dense slice of component values.
    pub fn as_slice(&self) -> &[T] {
        self.dense.as_slice()
    }

    /// Returns the mutable dense slice of component values.
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        self.dense.as_mut_slice()
    }

    /// Returns a raw const pointer to the 64-byte-aligned dense buffer.
    pub fn as_ptr(&self) -> *const T {
        self.dense.as_ptr()
    }

    /// Returns the slice of [`EntityId`]s parallel to [`Self::as_slice`].
    pub fn entities(&self) -> &[EntityId] {
        &self.dense_entities
    }

    /// Returns the number of stored components.
    pub fn len(&self) -> usize {
        self.dense.len()
    }

    /// Returns `true` if no components are stored.
    pub fn is_empty(&self) -> bool {
        self.dense.is_empty()
    }
}

impl<T: Copy> Default for ComponentStorage<T> {
    fn default() -> Self {
        Self::new()
    }
}

type RemoveEntityFn = fn(&mut dyn Any, EntityId) -> bool;

/// Entity-Component-System world storing type-erased SoA component columns.
#[derive(Default)]
pub struct EcsWorld {
    allocator: EntityAllocator,
    storages: BTreeMap<TypeId, Box<dyn Any>>,
    removers: BTreeMap<TypeId, RemoveEntityFn>,
}

impl EcsWorld {
    /// Creates an empty ECS world.
    pub fn new() -> Self {
        Self::default()
    }

    /// Spawns a new entity and returns its generational [`EntityId`].
    pub fn spawn(&mut self) -> EntityId {
        self.allocator.spawn()
    }

    /// Despawns `id` and removes its components from every registered storage.
    ///
    /// Returns `false` if `id` is not alive.
    pub fn despawn(&mut self, id: EntityId) -> bool {
        if !self.allocator.despawn(id) {
            return false;
        }
        for (ty, storage) in &mut self.storages {
            let remove_fn = self.removers[ty];
            remove_fn(storage.as_mut(), id);
        }
        true
    }

    /// Checks whether `id` is currently alive.
    pub fn is_alive(&self, id: EntityId) -> bool {
        self.allocator.is_alive(id)
    }

    /// Inserts or updates component `T` on a live entity.
    ///
    /// Returns the previous value if overwritten, or `None` if inserted anew or `id` is dead.
    pub fn insert<T: Copy + 'static>(&mut self, id: EntityId, value: T) -> Option<T> {
        if !self.is_alive(id) {
            return None;
        }
        let ty = TypeId::of::<T>();
        self.removers.entry(ty).or_insert(remove_erased::<T>);
        let storage = self
            .storages
            .entry(ty)
            .or_insert_with(|| Box::new(ComponentStorage::<T>::new()));
        let typed = storage
            .downcast_mut::<ComponentStorage<T>>()
            .expect("TypeId mismatch in EcsWorld storage");
        typed.insert(id, value)
    }

    /// Returns a shared reference to component `T` on a live entity.
    pub fn get<T: Copy + 'static>(&self, id: EntityId) -> Option<&T> {
        if !self.is_alive(id) {
            return None;
        }
        self.column::<T>()?.get(id)
    }

    /// Returns a mutable reference to component `T` on a live entity.
    pub fn get_mut<T: Copy + 'static>(&mut self, id: EntityId) -> Option<&mut T> {
        if !self.is_alive(id) {
            return None;
        }
        self.column_mut::<T>()?.get_mut(id)
    }

    /// Removes component `T` from a live entity and returns it if present.
    pub fn remove<T: Copy + 'static>(&mut self, id: EntityId) -> Option<T> {
        if !self.is_alive(id) {
            return None;
        }
        self.column_mut::<T>()?.remove(id)
    }

    /// Returns a shared reference to the dense storage column for component `T`.
    pub fn column<T: Copy + 'static>(&self) -> Option<&ComponentStorage<T>> {
        self.storages
            .get(&TypeId::of::<T>())
            .and_then(|s| s.downcast_ref::<ComponentStorage<T>>())
    }

    /// Returns a mutable reference to the dense storage column for component `T`.
    pub fn column_mut<T: Copy + 'static>(&mut self) -> Option<&mut ComponentStorage<T>> {
        self.storages
            .get_mut(&TypeId::of::<T>())
            .and_then(|s| s.downcast_mut::<ComponentStorage<T>>())
    }

    /// Returns the number of currently live entities.
    pub fn entity_count(&self) -> usize {
        self.allocator.alive_count()
    }
}

fn remove_erased<T: Copy + 'static>(storage: &mut dyn Any, id: EntityId) -> bool {
    storage
        .downcast_mut::<ComponentStorage<T>>()
        .is_some_and(|typed| typed.remove(id).is_some())
}
