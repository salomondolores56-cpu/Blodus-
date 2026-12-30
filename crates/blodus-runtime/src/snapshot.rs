//! Zero-Load memory-mapped snapshot format using relative offsets (Blueprint §3.3 & §4.1).

use std::collections::BTreeSet;
use std::ops::Range;
use std::path::Path;

use blodus_pal::{MappedRegion, NativePal, PlatformMemory, PlatformSystem};

use crate::error::RuntimeError;
use crate::soa::{aligned_size, CACHE_LINE_BYTES};

/// Magic bytes stored at offset 0 of every Blodus snapshot file.
pub const SNAPSHOT_MAGIC: [u8; 8] = *b"BLODSNAP";

/// Current binary snapshot format version.
pub const SNAPSHOT_VERSION: u32 = 1;

/// Fixed size of the Little-Endian snapshot header in bytes.
pub const SNAPSHOT_HEADER_SIZE: usize = 64;

/// Fixed size of each Little-Endian column directory entry in bytes.
pub const SNAPSHOT_DIR_ENTRY_SIZE: usize = 64;

/// Maximum UTF-8 byte length of a column name in the snapshot directory.
pub const MAX_COLUMN_NAME_LEN: usize = 32;

/// Signed byte offset relative to a mapped snapshot base address (`Ptr_virtual = B + Delta`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct RelativeOffset(pub i64);

impl RelativeOffset {
    /// Resolves `self` and `len` against a buffer of size `base_len` with bounds checking.
    pub fn resolve_range(&self, base_len: usize, len: usize) -> Result<Range<usize>, RuntimeError> {
        if self.0 < 0 {
            return Err(RuntimeError::OutOfBounds(format!(
                "negative relative offset: {}",
                self.0
            )));
        }
        let start = usize::try_from(self.0)
            .map_err(|_| RuntimeError::OutOfBounds(format!("offset {} exceeds usize", self.0)))?;
        let end = start
            .checked_add(len)
            .ok_or_else(|| RuntimeError::Overflow("relative offset + len overflow".into()))?;
        if end > base_len {
            return Err(RuntimeError::OutOfBounds(format!(
                "range {start}..{end} exceeds snapshot length {base_len}"
            )));
        }
        Ok(start..end)
    }

    /// Resolves a shared byte slice at `base + self.0` of length `len`.
    pub fn resolve_slice<'a>(&self, base: &'a [u8], len: usize) -> Result<&'a [u8], RuntimeError> {
        let range = self.resolve_range(base.len(), len)?;
        Ok(&base[range])
    }

    /// Resolves a mutable byte slice at `base + self.0` of length `len`.
    pub fn resolve_slice_mut<'a>(
        &self,
        base: &'a mut [u8],
        len: usize,
    ) -> Result<&'a mut [u8], RuntimeError> {
        let range = self.resolve_range(base.len(), len)?;
        Ok(&mut base[range])
    }
}

struct PendingColumn {
    name: String,
    elem_size: u64,
    count: u64,
    aligned_bytes: u64,
    bytes: Vec<u8>,
}

/// Builder for deterministic Little-Endian Zero-Load snapshot files.
pub struct SnapshotBuilder {
    entity_count: u64,
    columns: Vec<PendingColumn>,
    names: BTreeSet<String>,
}

impl SnapshotBuilder {
    /// Creates a new snapshot builder for `entity_count` entities.
    pub fn new(entity_count: u64) -> Self {
        Self {
            entity_count,
            columns: Vec::new(),
            names: BTreeSet::new(),
        }
    }

    /// Adds a raw column payload after validating name, dimensions, and byte length.
    pub fn add_column_bytes(
        &mut self,
        name: &str,
        elem_size: usize,
        count: usize,
        bytes: &[u8],
    ) -> Result<&mut Self, RuntimeError> {
        if name.is_empty() {
            return Err(RuntimeError::InvalidSnapshot(
                "column name cannot be empty".into(),
            ));
        }
        if name.len() > MAX_COLUMN_NAME_LEN {
            return Err(RuntimeError::InvalidSnapshot(format!(
                "column name '{name}' exceeds {MAX_COLUMN_NAME_LEN} bytes"
            )));
        }
        if name.bytes().any(|b| b == 0) {
            return Err(RuntimeError::InvalidSnapshot(format!(
                "column name '{name}' contains a NUL byte"
            )));
        }
        if self.names.contains(name) {
            return Err(RuntimeError::InvalidSnapshot(format!(
                "duplicate column name '{name}'"
            )));
        }

        let raw_len = count
            .checked_mul(elem_size)
            .ok_or_else(|| RuntimeError::Overflow("column byte length overflow".into()))?;
        if bytes.len() != raw_len {
            return Err(RuntimeError::InvalidSnapshot(format!(
                "column '{name}' expected {raw_len} bytes ({count} * {elem_size}), got {}",
                bytes.len()
            )));
        }
        let aligned = aligned_size(count, elem_size)
            .ok_or_else(|| RuntimeError::Overflow("aligned column byte size overflow".into()))?;

        self.names.insert(name.to_string());
        self.columns.push(PendingColumn {
            name: name.to_string(),
            elem_size: elem_size as u64,
            count: count as u64,
            aligned_bytes: aligned as u64,
            bytes: bytes.to_vec(),
        });
        Ok(self)
    }

    /// Serializes the snapshot into a contiguous Little-Endian byte vector.
    pub fn build_bytes(&self) -> Result<Vec<u8>, RuntimeError> {
        let dir_bytes = self
            .columns
            .len()
            .checked_mul(SNAPSHOT_DIR_ENTRY_SIZE)
            .ok_or_else(|| RuntimeError::Overflow("directory table size overflow".into()))?;
        let payload_start = SNAPSHOT_HEADER_SIZE
            .checked_add(dir_bytes)
            .ok_or_else(|| RuntimeError::Overflow("payload start offset overflow".into()))?;

        let mut payload_size: usize = 0;
        for col in &self.columns {
            let col_aligned = usize::try_from(col.aligned_bytes)
                .map_err(|_| RuntimeError::Overflow("column aligned size exceeds usize".into()))?;
            payload_size = payload_size
                .checked_add(col_aligned)
                .ok_or_else(|| RuntimeError::Overflow("total payload size overflow".into()))?;
        }

        let total_size = payload_start
            .checked_add(payload_size)
            .ok_or_else(|| RuntimeError::Overflow("total snapshot size overflow".into()))?;
        let mut out = vec![0u8; total_size];

        // 64-byte header
        out[0..8].copy_from_slice(&SNAPSHOT_MAGIC);
        out[8..12].copy_from_slice(&SNAPSHOT_VERSION.to_le_bytes());
        out[12..16].copy_from_slice(&0u32.to_le_bytes());
        out[16..24].copy_from_slice(&self.entity_count.to_le_bytes());
        out[24..32].copy_from_slice(&(self.columns.len() as u64).to_le_bytes());
        out[32..40].copy_from_slice(&(SNAPSHOT_HEADER_SIZE as i64).to_le_bytes());
        out[40..48].copy_from_slice(&(payload_size as u64).to_le_bytes());

        // Directory entries + 64-byte-aligned payloads
        let mut cursor = payload_start;
        for (idx, col) in self.columns.iter().enumerate() {
            let entry_off = SNAPSHOT_HEADER_SIZE + idx * SNAPSHOT_DIR_ENTRY_SIZE;
            let name_bytes = col.name.as_bytes();
            out[entry_off..entry_off + name_bytes.len()].copy_from_slice(name_bytes);
            out[entry_off + 32..entry_off + 40].copy_from_slice(&col.elem_size.to_le_bytes());
            out[entry_off + 40..entry_off + 48].copy_from_slice(&col.count.to_le_bytes());
            let data_offset = i64::try_from(cursor)
                .map_err(|_| RuntimeError::Overflow("data offset exceeds i64".into()))?;
            out[entry_off + 48..entry_off + 56].copy_from_slice(&data_offset.to_le_bytes());
            out[entry_off + 56..entry_off + 64].copy_from_slice(&col.aligned_bytes.to_le_bytes());

            let raw_len = col.bytes.len();
            out[cursor..cursor + raw_len].copy_from_slice(&col.bytes);
            cursor += col.aligned_bytes as usize;
        }

        Ok(out)
    }

    /// Serializes and writes the snapshot atomically via [`NativePal::atomic_write_file`].
    pub fn write_to_path(&self, path: &Path) -> Result<(), RuntimeError> {
        let bytes = self.build_bytes()?;
        NativePal::atomic_write_file(path, &bytes)?;
        Ok(())
    }
}

struct SnapshotColumnEntry {
    name: String,
    data_offset: RelativeOffset,
    raw_bytes: usize,
}

/// Memory-mapped Zero-Load snapshot validated on open.
pub struct ZeroLoadSnapshot {
    region: MappedRegion,
    entity_count: u64,
    columns: Vec<SnapshotColumnEntry>,
}

impl ZeroLoadSnapshot {
    /// Opens and validates a snapshot file using the supplied [`PlatformMemory`] backend.
    pub fn open<P: PlatformMemory>(path: &Path, read_only: bool) -> Result<Self, RuntimeError> {
        let region = P::map_snapshot(path, read_only)?;
        let bytes = region.as_slice();

        if bytes.len() < SNAPSHOT_HEADER_SIZE {
            return Err(RuntimeError::InvalidSnapshot(format!(
                "file too small for header: {} < {SNAPSHOT_HEADER_SIZE}",
                bytes.len()
            )));
        }

        if bytes[0..8] != SNAPSHOT_MAGIC {
            return Err(RuntimeError::InvalidSnapshot("invalid magic bytes".into()));
        }

        let version = read_u32_le(bytes, 8);
        if version != SNAPSHOT_VERSION {
            return Err(RuntimeError::InvalidSnapshot(format!(
                "unsupported snapshot version: {version}"
            )));
        }

        let _flags = read_u32_le(bytes, 12);
        let entity_count = read_u64_le(bytes, 16);
        let column_count_u64 = read_u64_le(bytes, 24);
        let table_offset = RelativeOffset(read_i64_le(bytes, 32));
        let payload_size_u64 = read_u64_le(bytes, 40);

        let column_count = usize::try_from(column_count_u64)
            .map_err(|_| RuntimeError::Overflow("column_count exceeds usize".into()))?;
        let dir_bytes = column_count
            .checked_mul(SNAPSHOT_DIR_ENTRY_SIZE)
            .ok_or_else(|| RuntimeError::Overflow("directory byte size overflow".into()))?;
        let dir_range = table_offset.resolve_range(bytes.len(), dir_bytes)?;
        if dir_range.start < SNAPSHOT_HEADER_SIZE {
            return Err(RuntimeError::InvalidSnapshot(
                "directory table overlaps snapshot header".into(),
            ));
        }

        let payload_size = usize::try_from(payload_size_u64)
            .map_err(|_| RuntimeError::Overflow("payload_size exceeds usize".into()))?;
        let payload_end = dir_range
            .end
            .checked_add(payload_size)
            .ok_or_else(|| RuntimeError::Overflow("payload end offset overflow".into()))?;
        if payload_end > bytes.len() {
            return Err(RuntimeError::OutOfBounds(format!(
                "declared payload end {payload_end} exceeds file length {}",
                bytes.len()
            )));
        }

        let mut columns = Vec::with_capacity(column_count);
        let mut seen = BTreeSet::new();

        for idx in 0..column_count {
            let entry_off = dir_range.start + idx * SNAPSHOT_DIR_ENTRY_SIZE;
            let raw_name = &bytes[entry_off..entry_off + MAX_COLUMN_NAME_LEN];
            let name_len = raw_name
                .iter()
                .position(|&b| b == 0)
                .unwrap_or(MAX_COLUMN_NAME_LEN);
            let name = std::str::from_utf8(&raw_name[..name_len])
                .map_err(|err| {
                    RuntimeError::InvalidSnapshot(format!("invalid column UTF-8: {err}"))
                })?
                .to_string();
            if name.is_empty() {
                return Err(RuntimeError::InvalidSnapshot(
                    "empty column name in directory".into(),
                ));
            }
            if !seen.insert(name.clone()) {
                return Err(RuntimeError::InvalidSnapshot(format!(
                    "duplicate column name '{name}' in directory"
                )));
            }

            let elem_size_u64 = read_u64_le(bytes, entry_off + 32);
            let count_u64 = read_u64_le(bytes, entry_off + 40);
            let data_offset = RelativeOffset(read_i64_le(bytes, entry_off + 48));
            let aligned_bytes_u64 = read_u64_le(bytes, entry_off + 56);

            let elem_size = usize::try_from(elem_size_u64)
                .map_err(|_| RuntimeError::Overflow("elem_size exceeds usize".into()))?;
            let count = usize::try_from(count_u64)
                .map_err(|_| RuntimeError::Overflow("count exceeds usize".into()))?;
            let raw_bytes = count
                .checked_mul(elem_size)
                .ok_or_else(|| RuntimeError::Overflow("column raw_bytes overflow".into()))?;
            let expected_aligned = aligned_size(count, elem_size)
                .ok_or_else(|| RuntimeError::Overflow("expected aligned size overflow".into()))?;
            let aligned_bytes = usize::try_from(aligned_bytes_u64)
                .map_err(|_| RuntimeError::Overflow("aligned_bytes exceeds usize".into()))?;

            if aligned_bytes != expected_aligned {
                return Err(RuntimeError::InvalidSnapshot(format!(
                    "column '{name}' aligned_bytes {aligned_bytes} != expected {expected_aligned}"
                )));
            }

            let data_range = data_offset.resolve_range(payload_end, aligned_bytes)?;
            if data_range.start < dir_range.end {
                return Err(RuntimeError::OutOfBounds(format!(
                    "column '{name}' data offset {} overlaps header/directory ending at {}",
                    data_range.start, dir_range.end
                )));
            }
            if data_range.start % CACHE_LINE_BYTES != 0 {
                return Err(RuntimeError::InvalidSnapshot(format!(
                    "column '{name}' data offset {} is not {CACHE_LINE_BYTES}-byte aligned",
                    data_range.start
                )));
            }

            columns.push(SnapshotColumnEntry {
                name,
                data_offset,
                raw_bytes,
            });
        }

        Ok(Self {
            region,
            entity_count,
            columns,
        })
    }

    /// Opens and validates a snapshot file using [`NativePal`].
    pub fn open_native(path: &Path, read_only: bool) -> Result<Self, RuntimeError> {
        Self::open::<NativePal>(path, read_only)
    }

    /// Returns the entity count recorded in the snapshot header.
    pub fn entity_count(&self) -> u64 {
        self.entity_count
    }

    /// Returns the names of all columns in directory order.
    pub fn column_names(&self) -> Vec<&str> {
        self.columns.iter().map(|c| c.name.as_str()).collect()
    }

    /// Returns a shared byte slice covering the payload of column `name`.
    pub fn column_bytes(&self, name: &str) -> Result<&[u8], RuntimeError> {
        let entry = self
            .columns
            .iter()
            .find(|c| c.name == name)
            .ok_or_else(|| RuntimeError::ColumnNotFound(name.to_string()))?;
        entry
            .data_offset
            .resolve_slice(self.region.as_slice(), entry.raw_bytes)
    }

    /// Returns a mutable byte slice covering the payload of column `name`.
    pub fn column_bytes_mut(&mut self, name: &str) -> Result<&mut [u8], RuntimeError> {
        let entry = self
            .columns
            .iter()
            .find(|c| c.name == name)
            .ok_or_else(|| RuntimeError::ColumnNotFound(name.to_string()))?;
        let offset = entry.data_offset;
        let len = entry.raw_bytes;
        let base = self.region.as_mut_slice()?;
        offset.resolve_slice_mut(base, len)
    }

    /// Flushes dirty mapped pages back to disk using the supplied [`PlatformMemory`] backend.
    pub fn flush<P: PlatformMemory>(&self) -> Result<(), RuntimeError> {
        P::flush_snapshot(&self.region)?;
        Ok(())
    }

    /// Flushes dirty mapped pages back to disk using [`NativePal`].
    pub fn flush_native(&self) -> Result<(), RuntimeError> {
        Self::flush::<NativePal>(self)
    }
}

fn read_u32_le(bytes: &[u8], offset: usize) -> u32 {
    u32::from_le_bytes([
        bytes[offset],
        bytes[offset + 1],
        bytes[offset + 2],
        bytes[offset + 3],
    ])
}

fn read_u64_le(bytes: &[u8], offset: usize) -> u64 {
    u64::from_le_bytes([
        bytes[offset],
        bytes[offset + 1],
        bytes[offset + 2],
        bytes[offset + 3],
        bytes[offset + 4],
        bytes[offset + 5],
        bytes[offset + 6],
        bytes[offset + 7],
    ])
}

fn read_i64_le(bytes: &[u8], offset: usize) -> i64 {
    i64::from_le_bytes([
        bytes[offset],
        bytes[offset + 1],
        bytes[offset + 2],
        bytes[offset + 3],
        bytes[offset + 4],
        bytes[offset + 5],
        bytes[offset + 6],
        bytes[offset + 7],
    ])
}
