//! Implementación Unix (Linux y macOS) de la capa PAL usando `libc`.

use std::ffi::{c_void, CStr, CString};
use std::fs::OpenOptions;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::io::AsRawFd;
use std::path::Path;
use std::sync::Mutex;

use crate::{DynamicHandle, MappedRegion, PalError};

// Serializa las llamadas a `dlopen`/`dlsym`/`dlclose` para leer `dlerror()` sin
// condiciones de carrera en implementaciones POSIX estrictas.
static DL_LOCK: Mutex<()> = Mutex::new(());

/// No se necesitan descriptores adicionales en Unix tras llamar a `mmap`.
pub(crate) struct PlatformMapping;

pub(crate) fn map_snapshot(path: &Path, read_only: bool) -> Result<MappedRegion, PalError> {
    let file = OpenOptions::new().read(true).write(!read_only).open(path)?;
    let len_u64 = file.metadata()?.len();
    if len_u64 == 0 {
        return Err(PalError::EmptyFile);
    }
    let len = usize::try_from(len_u64)
        .map_err(|_| PalError::MappingFailed("file size exceeds addressable memory".into()))?;

    let prot = if read_only {
        libc::PROT_READ
    } else {
        libc::PROT_READ | libc::PROT_WRITE
    };

    // SAFETY: `file` es un descriptor válido con al menos `len` bytes y `len > 0`.
    let ptr = unsafe {
        libc::mmap(
            std::ptr::null_mut(),
            len,
            prot,
            libc::MAP_SHARED,
            file.as_raw_fd(),
            0,
        )
    };
    if ptr == libc::MAP_FAILED {
        return Err(PalError::MappingFailed(
            std::io::Error::last_os_error().to_string(),
        ));
    }

    Ok(MappedRegion::new(
        ptr.cast::<u8>(),
        len,
        read_only,
        PlatformMapping,
    ))
}

pub(crate) fn flush_snapshot(region: &MappedRegion) -> Result<(), PalError> {
    // SAFETY: `region.ptr` es la dirección base alineada devuelta por `mmap`
    // y `region.len` coincide con la longitud mapeada.
    let rc = unsafe { libc::msync(region.ptr.cast::<c_void>(), region.len, libc::MS_SYNC) };
    if rc != 0 {
        return Err(PalError::FlushFailed(
            std::io::Error::last_os_error().to_string(),
        ));
    }
    Ok(())
}

pub(crate) fn unmap_region(ptr: *mut u8, len: usize, _mapping: &mut PlatformMapping) {
    // SAFETY: `ptr` y `len` provienen de una llamada exitosa previa a `mmap`.
    unsafe {
        let _ = libc::munmap(ptr.cast::<c_void>(), len);
    }
}

pub(crate) fn load_module(path: &Path) -> Result<DynamicHandle, PalError> {
    let c_path = path_to_cstring(path)?;
    let _guard = DL_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    // SAFETY: Se limpia el error previo antes de invocar `dlopen` con una ruta
    // terminada en NUL.
    let raw = unsafe {
        let _ = libc::dlerror();
        libc::dlopen(c_path.as_ptr(), libc::RTLD_NOW | libc::RTLD_LOCAL)
    };
    if raw.is_null() {
        return Err(PalError::ModuleLoad(read_dlerror("dlopen failed")));
    }
    Ok(DynamicHandle::new(raw, path.to_path_buf()))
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
    let _guard = DL_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    // SAFETY: `raw` es un manejador válido de `dlopen` y `c_name` termina en NUL.
    let (sym, err_msg) = unsafe {
        let _ = libc::dlerror();
        let sym = libc::dlsym(raw, c_name.as_ptr());
        let err_ptr = libc::dlerror();
        let err_msg = if err_ptr.is_null() {
            None
        } else {
            Some(CStr::from_ptr(err_ptr).to_string_lossy().into_owned())
        };
        (sym, err_msg)
    };
    if let Some(msg) = err_msg {
        return Err(PalError::SymbolNotFound(format!("{name}: {msg}")));
    }
    if sym.is_null() {
        return Err(PalError::SymbolNotFound(format!(
            "{name}: symbol resolved to null"
        )));
    }
    Ok(sym.cast_const())
}

pub(crate) fn unload_module_raw(raw: *mut c_void) -> Result<(), PalError> {
    let _guard = DL_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    // SAFETY: `raw` proviene de `dlopen` y se cierra una sola vez.
    let rc = unsafe {
        let _ = libc::dlerror();
        libc::dlclose(raw)
    };
    if rc != 0 {
        return Err(PalError::ModuleUnload(read_dlerror("dlclose failed")));
    }
    Ok(())
}

pub(crate) fn page_size() -> usize {
    // SAFETY: `sysconf(_SC_PAGESIZE)` no tiene efectos secundarios ni precondiciones.
    let size = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
    if size > 0 {
        size as usize
    } else {
        4096
    }
}

pub(crate) fn dynamic_lib_extension() -> &'static str {
    #[cfg(target_os = "macos")]
    {
        "dylib"
    }
    #[cfg(target_os = "linux")]
    {
        "so"
    }
}

pub(crate) fn atomic_replace_file(source: &Path, destination: &Path) -> Result<(), PalError> {
    std::fs::rename(source, destination).map_err(PalError::Io)
}

fn path_to_cstring(path: &Path) -> Result<CString, PalError> {
    let bytes = path.as_os_str().as_bytes();
    if bytes.is_empty() {
        return Err(PalError::InvalidPath("path is empty".into()));
    }
    CString::new(bytes).map_err(|_| PalError::InvalidPath("path contains interior NUL byte".into()))
}

fn read_dlerror(fallback: &str) -> String {
    // SAFETY: Debe invocarse inmediatamente después de una llamada `dl*` fallida
    // mientras se mantiene `DL_LOCK`.
    let ptr = unsafe { libc::dlerror() };
    if ptr.is_null() {
        fallback.to_string()
    } else {
        unsafe { CStr::from_ptr(ptr) }
            .to_string_lossy()
            .into_owned()
    }
}
