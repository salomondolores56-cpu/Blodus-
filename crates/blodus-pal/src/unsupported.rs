//! Implementación de respaldo para plataformas aún no soportadas.

use std::ffi::c_void;
use std::path::Path;

use crate::{AccessPattern, DynamicHandle, MappedRegion, NativeObjectProfile, PalError};

pub(crate) struct PlatformMapping;

pub(crate) fn map_snapshot(_path: &Path, _read_only: bool) -> Result<MappedRegion, PalError> {
    Err(PalError::UnsupportedPlatform)
}

pub(crate) fn flush_snapshot(_region: &MappedRegion) -> Result<(), PalError> {
    Err(PalError::UnsupportedPlatform)
}

pub(crate) fn advise(_region: &MappedRegion, _pattern: AccessPattern) -> Result<(), PalError> {
    Err(PalError::UnsupportedPlatform)
}

pub(crate) fn flush_snapshot_range(
    _region: &MappedRegion,
    _offset: usize,
    _len: usize,
) -> Result<(), PalError> {
    Err(PalError::UnsupportedPlatform)
}

pub(crate) fn unmap_region(_ptr: *mut u8, _len: usize, _mapping: &mut PlatformMapping) {}

pub(crate) fn load_module(_path: &Path) -> Result<DynamicHandle, PalError> {
    Err(PalError::UnsupportedPlatform)
}

pub(crate) unsafe fn resolve_symbol(
    _handle: &DynamicHandle,
    _name: &str,
) -> Result<*const c_void, PalError> {
    Err(PalError::UnsupportedPlatform)
}

pub(crate) fn unload_module_raw(_raw: *mut c_void) -> Result<(), PalError> {
    Err(PalError::UnsupportedPlatform)
}

pub(crate) fn page_size() -> usize {
    4096
}

pub(crate) fn dynamic_lib_extension() -> &'static str {
    ""
}

pub(crate) fn native_object_profile() -> NativeObjectProfile {
    NativeObjectProfile {
        object_extension: "o",
        position_independent: true,
    }
}

pub(crate) fn link_executable(_objects: &[&Path], _output: &Path) -> Result<(), PalError> {
    Err(PalError::UnsupportedPlatform)
}

pub(crate) fn atomic_replace_file(_source: &Path, _destination: &Path) -> Result<(), PalError> {
    Err(PalError::UnsupportedPlatform)
}
