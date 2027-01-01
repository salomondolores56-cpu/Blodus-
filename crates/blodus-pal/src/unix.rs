//! Implementación Unix (Linux y macOS) de la capa PAL usando `libc`.

use std::ffi::{c_void, CStr, CString};
use std::fs::OpenOptions;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::io::AsRawFd;
use std::path::Path;
use std::process::Command;
use std::sync::{Mutex, OnceLock};

use crate::{
    linker_override, AccessPattern, DynamicHandle, MappedRegion, NativeObjectProfile, PalError,
    WILLNEED_PREFETCH_LIMIT,
};

// Serializa las llamadas a `dlopen`/`dlsym`/`dlclose` para leer `dlerror()` sin
// condiciones de carrera en implementaciones POSIX estrictas.
static DL_LOCK: Mutex<()> = Mutex::new(());
static PAGE_SIZE: OnceLock<usize> = OnceLock::new();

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
    if len > isize::MAX as usize {
        return Err(PalError::MappingFailed(
            "file size exceeds isize::MAX".into(),
        ));
    }

    let prot = if read_only {
        libc::PROT_READ
    } else {
        libc::PROT_READ | libc::PROT_WRITE
    };

    // SAFETY: `file` es un descriptor válido con al menos `len` bytes y `len > 0`.
    // Rust `std::fs::File` abre el descriptor con `O_CLOEXEC`; tras `mmap`, el
    // descriptor se cierra automáticamente al salir de la función y la región
    // mapeada permanece válida hasta `munmap`.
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

    let page = page_size();
    debug_assert_eq!(
        (ptr as usize) % page,
        0,
        "mmap returned non-page-aligned pointer"
    );

    if read_only && len <= WILLNEED_PREFETCH_LIMIT {
        // SAFETY: `ptr` y `len` corresponden exactamente al mapeo recién creado.
        // El prefetch es best-effort: se ignora un posible error del hint.
        unsafe {
            let _ = libc::madvise(ptr, len, libc::MADV_WILLNEED);
        }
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

pub(crate) fn advise(region: &MappedRegion, pattern: AccessPattern) -> Result<(), PalError> {
    let advice = match pattern {
        AccessPattern::Normal => libc::MADV_NORMAL,
        AccessPattern::Sequential => libc::MADV_SEQUENTIAL,
        AccessPattern::Random => libc::MADV_RANDOM,
        AccessPattern::WillNeed => libc::MADV_WILLNEED,
    };
    // SAFETY: `region.ptr` está alineado a página y `region.len` coincide con la
    // longitud de la región mapeada viva.
    let rc = unsafe { libc::madvise(region.ptr.cast::<c_void>(), region.len, advice) };
    if rc != 0 {
        return Err(PalError::MappingFailed(
            std::io::Error::last_os_error().to_string(),
        ));
    }
    Ok(())
}

pub(crate) fn flush_snapshot_range(
    region: &MappedRegion,
    offset: usize,
    len: usize,
) -> Result<(), PalError> {
    let page = page_size();
    let aligned_start = offset & !(page - 1);
    let aligned_len = len
        .checked_add(offset - aligned_start)
        .ok_or_else(|| PalError::InvalidRange("aligned flush length overflow".into()))?;
    // SAFETY: `NativePal::flush_snapshot_range` validó que `offset + len <= region.len`,
    // `aligned_start` está alineado a página y `msync` opera sobre páginas dentro del mapeo.
    let rc = unsafe {
        libc::msync(
            region.ptr.add(aligned_start).cast::<c_void>(),
            aligned_len,
            libc::MS_SYNC,
        )
    };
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
    *PAGE_SIZE.get_or_init(|| {
        // SAFETY: `sysconf(_SC_PAGESIZE)` no tiene efectos secundarios ni precondiciones.
        let size = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
        usize::try_from(size)
            .ok()
            .filter(|s| s.is_power_of_two())
            .unwrap_or(4096)
    })
}

pub(crate) fn native_object_profile() -> NativeObjectProfile {
    NativeObjectProfile {
        object_extension: "o",
        position_independent: true,
    }
}

pub(crate) fn link_executable(objects: &[&Path], output: &Path) -> Result<(), PalError> {
    let driver = linker_override()
        .or_else(|| {
            std::env::var("CC")
                .ok()
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty())
        })
        .unwrap_or_else(|| "cc".to_string());

    let output_res = Command::new(&driver)
        .args(objects)
        .arg("-o")
        .arg(output)
        .output()
        .map_err(|err| {
            if err.kind() == std::io::ErrorKind::NotFound {
                PalError::LinkerNotFound(format!(
                    "no se encontró el enlazador '{driver}'; instale un compilador C o defina BLODUS_LINKER"
                ))
            } else {
                PalError::LinkFailed(format!("error al ejecutar '{driver}': {err}"))
            }
        })?;

    if !output_res.status.success() {
        let stderr = String::from_utf8_lossy(&output_res.stderr)
            .trim()
            .to_string();
        let detail = if stderr.is_empty() {
            String::from_utf8_lossy(&output_res.stdout)
                .trim()
                .to_string()
        } else {
            stderr
        };
        return Err(PalError::LinkFailed(detail));
    }

    Ok(())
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
        // SAFETY: `ptr` no es nulo y apunta a una cadena terminada en NUL devuelta
        // por `dlerror()` mientras se mantiene `DL_LOCK`.
        unsafe { CStr::from_ptr(ptr) }
            .to_string_lossy()
            .into_owned()
    }
}
