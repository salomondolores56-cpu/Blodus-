//! Generational 64-bit entity identifiers and O(1) slot allocator (Blueprint §3.3).

use std::fmt;

/// Generational entity handle packed as `(generation << 32) | index`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct EntityId(u64);

impl EntityId {
    /// Packs a 32-bit slot `index` and 32-bit `generation` into a 64-bit identifier.
    pub const fn new(index: u32, generation: u32) -> Self {
        Self(((generation as u64) << 32) | (index as u64))
    }

    /// Reconstructs an [`EntityId`] from its raw 64-bit representation.
    pub const fn from_raw(raw: u64) -> Self {
        Self(raw)
    }

    /// Returns the raw packed 64-bit value.
    pub const fn to_raw(self) -> u64 {
        self.0
    }

    /// Extracts the lower 32-bit slot index.
    pub const fn index(self) -> u32 {
        self.0 as u32
    }

    /// Extracts the upper 32-bit generation counter.
    pub const fn generation(self) -> u32 {
        (self.0 >> 32) as u32
    }
}

impl fmt::Display for EntityId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "EntityId({}:{})", self.index(), self.generation())
    }
}

/// O(1) generational entity allocator with slot recycling.
#[derive(Debug, Default)]
pub struct EntityAllocator {
    generations: Vec<u32>,
    alive: Vec<bool>,
    free_list: Vec<u32>,
    alive_count: usize,
}

impl EntityAllocator {
    /// Creates an empty allocator.
    pub fn new() -> Self {
        Self::default()
    }

    /// Allocates a new live [`EntityId`], recycling a previously despawned slot if available.
    pub fn spawn(&mut self) -> EntityId {
        if let Some(index) = self.free_list.pop() {
            let slot = index as usize;
            self.alive[slot] = true;
            self.alive_count += 1;
            return EntityId::new(index, self.generations[slot]);
        }

        let index = u32::try_from(self.generations.len())
            .expect("EntityAllocator exceeded u32::MAX entity slots");
        self.generations.push(0);
        self.alive.push(true);
        self.alive_count += 1;
        EntityId::new(index, 0)
    }

    /// Despawns `id`, bumps its slot generation, and recycles the slot.
    ///
    /// Returns `false` if `id` is out of range, already despawned, or has a stale generation.
    pub fn despawn(&mut self, id: EntityId) -> bool {
        if !self.is_alive(id) {
            return false;
        }
        let index = id.index();
        let slot = index as usize;
        self.alive[slot] = false;
        self.generations[slot] = self.generations[slot].wrapping_add(1);
        self.free_list.push(index);
        self.alive_count -= 1;
        true
    }

    /// Checks in O(1) whether `id` refers to a currently live entity.
    pub fn is_alive(&self, id: EntityId) -> bool {
        let slot = id.index() as usize;
        slot < self.generations.len()
            && self.alive[slot]
            && self.generations[slot] == id.generation()
    }

    /// Returns the number of currently live entities.
    pub fn alive_count(&self) -> usize {
        self.alive_count
    }

    /// Returns the total number of slots allocated so far (live + free).
    pub fn capacity(&self) -> usize {
        self.generations.len()
    }
}
