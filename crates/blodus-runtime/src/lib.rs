//! Runtime de Blodus: ECS SoA, arranque Zero-Load mmap y Hot-Patching RCU.

pub mod entity;
pub mod error;
pub mod rcu;
pub mod snapshot;
pub mod soa;

pub use entity::{EntityAllocator, EntityId};
pub use error::RuntimeError;
pub use rcu::{EpochGuard, EpochTracker, HotPatchSlot, PatchGuard};
pub use snapshot::{
    RelativeOffset, SnapshotBuilder, ZeroLoadSnapshot, MAX_COLUMN_NAME_LEN,
    SNAPSHOT_DIR_ENTRY_SIZE, SNAPSHOT_HEADER_SIZE, SNAPSHOT_MAGIC, SNAPSHOT_VERSION,
};
pub use soa::{aligned_size, ComponentStorage, EcsWorld, SoaColumn, CACHE_LINE_BYTES};

/// Identificador canónico de este crate dentro del workspace.
pub const CRATE_NAME: &str = "blodus-runtime";

#[cfg(test)]
mod tests;
