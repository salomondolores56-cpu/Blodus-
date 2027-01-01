//! Implementación Windows de la capa PAL usando llamadas directas a `kernel32.dll`.

use std::ffi::{c_char, c_void, CString};
use std::fs::{File, OpenOptions};
use std::os::windows::ffi::OsStrExt;
use std::os::windows::io::AsRawHandle;
use std::path::Path;
use std::process::Command;
use std::sync::OnceLock;

use crate::{
    linker_override, AccessPattern, DynamicHandle, MappedRegion, NativeObjectProfile, PalError,
    WILLNEED_PREFETCH_LIMIT,
};

static PAGE_SIZE: OnceLock<usize> = OnceLock::new();

type Handle = *mut c_void;
type HModule = *mut c_void;

const PAGE_READONLY: u32 = 0x02;
const PAGE_READWRITE: u32 = 0x04;
const FILE_MAP_WRITE: u32 = 0x0002;
const FILE_MAP_READ: u32 = 0x0004;
const MOVEFILE_REPLACE_EXISTING: u32 = 0x0000_0001;
const MOVEFILE_WRITE_THROUGH: u32 = 0x0000_0008;

#[repr(C)]
struct SystemInfo {
    w_processor_architecture: u16,
    w_reserved: u16,
    dw_page_size: u32,
    lp_minimum_application_address: *mut c_void,
    lp_maximum_application_address: *mut c_void,
    dw_active_processor_mask: usize,
    dw_number_of_processors: u32,
    dw_processor_type: u32,
    dw_allocation_granularity: u32,
    w_processor_level: u16,
    w_processor_revision: u16,
}

#[repr(C)]
struct Win32MemoryRangeEntry {
    virtual_address: *mut c_void,
    number_of_bytes: usize,
}

#[link(name = "kernel32")]
extern "system" {
    fn CreateFileMappingW(
        h_file: Handle,
        lp_file_mapping_attributes: *const c_void,
        fl_protect: u32,
        dw_maximum_size_high: u32,
        dw_maximum_size_low: u32,
        lp_name: *const u16,
    ) -> Handle;
    fn MapViewOfFile(
        h_file_mapping_object: Handle,
        dw_desired_access: u32,
        dw_file_offset_high: u32,
        dw_file_offset_low: u32,
        dw_number_of_bytes_to_map: usize,
    ) -> *mut c_void;
    fn FlushViewOfFile(lp_base_address: *const c_void, dw_number_of_bytes_to_flush: usize) -> i32;
    fn FlushFileBuffers(h_file: Handle) -> i32;
    fn UnmapViewOfFile(lp_base_address: *const c_void) -> i32;
    fn CloseHandle(h_object: Handle) -> i32;
    fn GetCurrentProcess() -> Handle;
    fn PrefetchVirtualMemory(
        h_process: Handle,
        number_of_entries: usize,
        virtual_addresses: *const Win32MemoryRangeEntry,
        flags: u32,
    ) -> i32;
    fn LoadLibraryW(lp_lib_file_name: *const u16) -> HModule;
    fn GetProcAddress(h_module: HModule, lp_proc_name: *const c_char) -> *const c_void;
    fn FreeLibrary(h_lib_module: HModule) -> i32;
    fn GetSystemInfo(lp_system_info: *mut SystemInfo);
    fn MoveFileExW(
        lp_existing_file_name: *const u16,
        lp_new_file_name: *const u16,
        dw_flags: u32,
    ) -> i32;
    fn GetLastError() -> u32;
}

/// Recursos nativos Windows asociados a una región mapeada.
pub(crate) struct PlatformMapping {
    file: File,
    mapping: Handle,
}

impl Drop for PlatformMapping {
    fn drop(&mut self) {
        if !self.mapping.is_null() {
            // SAFETY: `self.mapping` fue creado por `CreateFileMappingW` y se
            // cierra una sola vez después de `UnmapViewOfFile`.
            unsafe {
                let _ = CloseHandle(self.mapping);
            }
            self.mapping = std::ptr::null_mut();
        }
    }
}

pub(crate) fn map_snapshot(path: &Path, read_only: bool) -> Result<MappedRegion, PalError> {
    let file = OpenOptions::new().read(true).write(!read_only).open(path)?;
    let len_u64 = file.metadata()?.len();
    if len_u64 == 0 {
        return Err(PalError::EmptyFile);
    }
    let len = usize::try_from(len_u64)
        .map_err(|_| PalError::MappingFailed("file size exceeds addressable memory".into()))?;
    if len > isize::MAX as usize {
        return Err(PalError::MappingFailed(
            "file size exceeds isize::MAX".into(),
        ));
    }

    let (protect, access) = if read_only {
        (PAGE_READONLY, FILE_MAP_READ)
    } else {
        (PAGE_READWRITE, FILE_MAP_READ | FILE_MAP_WRITE)
    };
    let max_size_high = (len_u64 >> 32) as u32;
    let max_size_low = (len_u64 & 0xFFFF_FFFF) as u32;

    // SAFETY: `file` permanece vivo dentro de `PlatformMapping` y el tamaño
    // especificado coincide exactamente con el tamaño actual no nulo del archivo.
    let mapping = unsafe {
        CreateFileMappingW(
            file.as_raw_handle(),
            std::ptr::null(),
            protect,
            max_size_high,
            max_size_low,
            std::ptr::null(),
        )
    };
    if mapping.is_null() {
        return Err(PalError::MappingFailed(format_win_error(
            "CreateFileMappingW",
            last_error(),
        )));
    }

    // SAFETY: `mapping` es un handle válido no nulo y `len` no excede el tamaño
    // del objeto de mapeo recién creado.
    let view = unsafe { MapViewOfFile(mapping, access, 0, 0, len) };
    if view.is_null() {
        let code = last_error();
        // SAFETY: `mapping` es válido y se libera en la ruta de error.
        unsafe {
            let _ = CloseHandle(mapping);
        }
        return Err(PalError::MappingFailed(format_win_error(
            "MapViewOfFile",
            code,
        )));
    }

    if read_only && len <= WILLNEED_PREFETCH_LIMIT {
        let entry = Win32MemoryRangeEntry {
            virtual_address: view,
            number_of_bytes: len,
        };
        // SAFETY: `view` y `len` corresponden al mapeo recién creado y
        // `GetCurrentProcess()` devuelve el pseudo-handle del proceso actual.
        // El prefetch es best-effort: se ignora un posible error.
        unsafe {
            let _ = PrefetchVirtualMemory(GetCurrentProcess(), 1, &entry, 0);
        }
    }

    Ok(MappedRegion::new(
        view.cast::<u8>(),
        len,
        read_only,
        PlatformMapping { file, mapping },
    ))
}

pub(crate) fn flush_snapshot(region: &MappedRegion) -> Result<(), PalError> {
    // SAFETY: `region.ptr` es la dirección base de una vista activa de `region.len`
    // bytes creada con `MapViewOfFile`.
    let view_ok = unsafe { FlushViewOfFile(region.ptr.cast::<c_void>(), region.len) };
    if view_ok == 0 {
        return Err(PalError::FlushFailed(format_win_error(
            "FlushViewOfFile",
            last_error(),
        )));
    }

    // SAFETY: `region.platform.file` es un handle abierto con permiso de escritura
    // (el caso de solo lectura se intercepta en `NativePal::flush_snapshot`).
    let file_ok = unsafe { FlushFileBuffers(region.platform.file.as_raw_handle()) };
    if file_ok == 0 {
        return Err(PalError::FlushFailed(format_win_error(
            "FlushFileBuffers",
            last_error(),
        )));
    }

    Ok(())
}

pub(crate) fn advise(region: &MappedRegion, pattern: AccessPattern) -> Result<(), PalError> {
    if pattern == AccessPattern::WillNeed {
        let entry = Win32MemoryRangeEntry {
            virtual_address: region.ptr.cast::<c_void>(),
            number_of_bytes: region.len,
        };
        // SAFETY: `region.ptr` y `region.len` corresponden a una vista activa
        // creada por `MapViewOfFile`.
        let ok = unsafe { PrefetchVirtualMemory(GetCurrentProcess(), 1, &entry, 0) };
        if ok == 0 {
            return Err(PalError::MappingFailed(format_win_error(
                "PrefetchVirtualMemory",
                last_error(),
            )));
        }
    }
    Ok(())
}

pub(crate) fn flush_snapshot_range(
    region: &MappedRegion,
    offset: usize,
    len: usize,
) -> Result<(), PalError> {
    // SAFETY: `NativePal::flush_snapshot_range` validó que `offset + len <= region.len`
    // y que la vista no es de solo lectura.
    let view_ok = unsafe { FlushViewOfFile(region.ptr.add(offset).cast::<c_void>(), len) };
    if view_ok == 0 {
        return Err(PalError::FlushFailed(format_win_error(
            "FlushViewOfFile",
            last_error(),
        )));
    }

    // SAFETY: `region.platform.file` es un handle abierto con permiso de escritura.
    let file_ok = unsafe { FlushFileBuffers(region.platform.file.as_raw_handle()) };
    if file_ok == 0 {
        return Err(PalError::FlushFailed(format_win_error(
            "FlushFileBuffers",
            last_error(),
        )));
    }

    Ok(())
}

pub(crate) fn unmap_region(ptr: *mut u8, _len: usize, _mapping: &mut PlatformMapping) {
    // SAFETY: `ptr` fue devuelto por `MapViewOfFile` y se desmapea una sola vez.
    unsafe {
        let _ = UnmapViewOfFile(ptr.cast::<c_void>());
    }
}

pub(crate) fn load_module(path: &Path) -> Result<DynamicHandle, PalError> {
    let wide = path_to_wide(path)?;
    // SAFETY: `wide` está terminado en NUL y es UTF-16 válido.
    let module = unsafe { LoadLibraryW(wide.as_ptr()) };
    if module.is_null() {
        return Err(PalError::ModuleLoad(format_win_error(
            "LoadLibraryW",
            last_error(),
        )));
    }
    Ok(DynamicHandle::new(module, path.to_path_buf()))
}

pub(crate) unsafe fn resolve_symbol(
    handle: &DynamicHandle,
    name: &str,
) -> Result<*const c_void, PalError> {
    let raw = handle.as_raw();
    if raw.is_null() {
        return Err(PalError::SymbolNotFound(
            "cannot resolve symbol from an unloaded module".into(),
        ));
    }
    let c_name = CString::new(name)
        .map_err(|_| PalError::InvalidPath("symbol name contains interior NUL byte".into()))?;
    // SAFETY: `raw` es un `HMODULE` cargado válido y `c_name` está terminado en NUL.
    let sym = unsafe { GetProcAddress(raw, c_name.as_ptr()) };
    if sym.is_null() {
        return Err(PalError::SymbolNotFound(format!(
            "{name}: {}",
            format_win_error("GetProcAddress", last_error())
        )));
    }
    Ok(sym)
}

pub(crate) fn unload_module_raw(raw: *mut c_void) -> Result<(), PalError> {
    // SAFETY: `raw` fue devuelto por `LoadLibraryW` y no se descarga más de una vez.
    let ok = unsafe { FreeLibrary(raw) };
    if ok == 0 {
        return Err(PalError::ModuleUnload(format_win_error(
            "FreeLibrary",
            last_error(),
        )));
    }
    Ok(())
}

pub(crate) fn page_size() -> usize {
    *PAGE_SIZE.get_or_init(|| {
        let mut info = std::mem::MaybeUninit::<SystemInfo>::zeroed();
        // SAFETY: `info` tiene el tamaño y alineación exactos de `SYSTEM_INFO`.
        let raw = unsafe {
            GetSystemInfo(info.as_mut_ptr());
            info.assume_init().dw_page_size
        };
        usize::try_from(raw)
            .ok()
            .filter(|s| s.is_power_of_two())
            .unwrap_or(4096)
    })
}

pub(crate) fn native_object_profile() -> NativeObjectProfile {
    // COFF en Windows no soporta las relocalizaciones GOTPCREL emitidas por Cranelift con `is_pic`.
    NativeObjectProfile {
        object_extension: "obj",
        position_independent: false,
    }
}

pub(crate) fn link_executable(objects: &[&Path], output: &Path) -> Result<(), PalError> {
    let mut cmd = if let Some(override_linker) = linker_override() {
        Command::new(override_linker)
    } else {
        let target = if cfg!(target_arch = "aarch64") {
            "aarch64-pc-windows-msvc"
        } else if cfg!(target_arch = "x86") {
            "i686-pc-windows-msvc"
        } else {
            "x86_64-pc-windows-msvc"
        };
        let tool = cc::windows_registry::find_tool(target, "link.exe").ok_or_else(|| {
            PalError::LinkerNotFound(
                "no se encontró link.exe de MSVC; instale Visual Studio Build Tools o defina BLODUS_LINKER"
                    .to_string(),
            )
        })?;
        tool.to_command()
    };

    cmd.arg("/NOLOGO")
        .arg("/SUBSYSTEM:CONSOLE")
        .arg(format!("/OUT:{}", output.display()));
    for obj in objects {
        cmd.arg(obj);
    }
    cmd.args([
        "libcmt.lib",
        "libvcruntime.lib",
        "libucrt.lib",
        "kernel32.lib",
    ]);

    let output_res = cmd.output().map_err(|err| {
        if err.kind() == std::io::ErrorKind::NotFound {
            PalError::LinkerNotFound(format!("no se pudo ejecutar el enlazador MSVC: {err}"))
        } else {
            PalError::LinkFailed(format!("error al ejecutar link.exe: {err}"))
        }
    })?;

    if !output_res.status.success() {
        let stdout = String::from_utf8_lossy(&output_res.stdout)
            .trim()
            .to_string();
        let stderr = String::from_utf8_lossy(&output_res.stderr)
            .trim()
            .to_string();
        let detail = match (stdout.is_empty(), stderr.is_empty()) {
            (false, false) => format!("{stdout}\n{stderr}"),
            (false, true) => stdout,
            (true, false) => stderr,
            (true, true) => "link.exe terminó con error sin salida".to_string(),
        };
        return Err(PalError::LinkFailed(detail));
    }

    Ok(())
}

pub(crate) fn dynamic_lib_extension() -> &'static str {
    "dll"
}

pub(crate) fn atomic_replace_file(source: &Path, destination: &Path) -> Result<(), PalError> {
    let src_wide = path_to_wide(source)?;
    let dst_wide = path_to_wide(destination)?;
    let flags = MOVEFILE_REPLACE_EXISTING | MOVEFILE_WRITE_THROUGH;
    // SAFETY: Ambas rutas están codificadas en UTF-16 válido terminado en NUL.
    let ok = unsafe { MoveFileExW(src_wide.as_ptr(), dst_wide.as_ptr(), flags) };
    if ok == 0 {
        let code = last_error();
        return Err(PalError::Io(std::io::Error::from_raw_os_error(code as i32)));
    }
    Ok(())
}

fn path_to_wide(path: &Path) -> Result<Vec<u16>, PalError> {
    if path.as_os_str().is_empty() {
        return Err(PalError::InvalidPath("path is empty".into()));
    }
    let mut wide: Vec<u16> = path.as_os_str().encode_wide().collect();
    if wide.contains(&0) {
        return Err(PalError::InvalidPath(
            "path contains interior NUL character".into(),
        ));
    }
    wide.push(0);
    Ok(wide)
}

fn last_error() -> u32 {
    // SAFETY: `GetLastError` no tiene precondiciones ni efectos secundarios.
    unsafe { GetLastError() }
}

fn format_win_error(api: &str, code: u32) -> String {
    let io_err = std::io::Error::from_raw_os_error(code as i32);
    format!("{api} failed (error {code}): {io_err}")
}
