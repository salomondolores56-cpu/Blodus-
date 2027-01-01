//! Capa de Abstracción de Sistema Operativo (Windows, Linux y macOS).

use std::ffi::c_void;
use std::fmt;
use std::fs::{File, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::slice;
use std::sync::atomic::{AtomicU64, Ordering};

#[cfg(target_os = "windows")]
mod windows;
#[cfg(target_os = "windows")]
use windows as platform;

#[cfg(any(target_os = "linux", target_os = "macos"))]
mod unix;
#[cfg(any(target_os = "linux", target_os = "macos"))]
use unix as platform;

#[cfg(not(any(target_os = "windows", target_os = "linux", target_os = "macos")))]
mod unsupported;
#[cfg(not(any(target_os = "windows", target_os = "linux", target_os = "macos")))]
use unsupported as platform;

/// Identificador canónico de este crate dentro del workspace.
pub const CRATE_NAME: &str = "blodus-pal";

static TEMP_FILE_COUNTER: AtomicU64 = AtomicU64::new(0);

/// Errores producidos por las operaciones de la capa PAL.
#[derive(Debug)]
pub enum PalError {
    /// Error de entrada/salida estándar del sistema operativo.
    Io(std::io::Error),
    /// El archivo objetivo tiene 0 bytes y no puede mapearse en memoria.
    EmptyFile,
    /// Se intentó obtener una vista mutable de un mapeo de solo lectura.
    ReadOnlyMapping,
    /// Fallo al crear o mapear la región de memoria en el sistema operativo.
    MappingFailed(String),
    /// Fallo al sincronizar la región mapeada con almacenamiento persistente.
    FlushFailed(String),
    /// Fallo al cargar una biblioteca dinámica nativa.
    ModuleLoad(String),
    /// Símbolo no encontrado dentro del módulo dinámico cargado.
    SymbolNotFound(String),
    /// Fallo al descargar un módulo dinámico nativo.
    ModuleUnload(String),
    /// Ruta o nombre de símbolo inválido (vacío o con byte NUL interior).
    InvalidPath(String),
    /// Rango de bytes inválido o fuera de los límites de la región mapeada.
    InvalidRange(String),
    /// No se encontró un enlazador nativo disponible en el sistema.
    LinkerNotFound(String),
    /// Fallo durante el enlazado del binario nativo.
    LinkFailed(String),
    /// Plataforma no soportada por esta compilación de `blodus-pal`.
    UnsupportedPlatform,
}

impl fmt::Display for PalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(err) => write!(f, "I/O error: {err}"),
            Self::EmptyFile => write!(f, "cannot map an empty (0-byte) file"),
            Self::ReadOnlyMapping => {
                write!(f, "cannot obtain a mutable slice from a read-only mapping")
            }
            Self::MappingFailed(msg) => write!(f, "memory mapping failed: {msg}"),
            Self::FlushFailed(msg) => write!(f, "snapshot flush failed: {msg}"),
            Self::ModuleLoad(msg) => write!(f, "failed to load dynamic module: {msg}"),
            Self::SymbolNotFound(msg) => write!(f, "symbol not found: {msg}"),
            Self::ModuleUnload(msg) => write!(f, "failed to unload dynamic module: {msg}"),
            Self::InvalidPath(msg) => write!(f, "invalid path or identifier: {msg}"),
            Self::InvalidRange(msg) => write!(f, "invalid byte range: {msg}"),
            Self::LinkerNotFound(msg) => write!(f, "native linker not found: {msg}"),
            Self::LinkFailed(msg) => write!(f, "native linking failed: {msg}"),
            Self::UnsupportedPlatform => write!(f, "unsupported operating system platform"),
        }
    }
}

impl std::error::Error for PalError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Io(err) => Some(err),
            _ => None,
        }
    }
}

impl From<std::io::Error> for PalError {
    fn from(err: std::io::Error) -> Self {
        Self::Io(err)
    }
}

/// Región de memoria mapeada directamente desde un archivo (Zero-Load).
pub struct MappedRegion {
    ptr: *mut u8,
    len: usize,
    read_only: bool,
    platform: platform::PlatformMapping,
}

impl MappedRegion {
    pub(crate) fn new(
        ptr: *mut u8,
        len: usize,
        read_only: bool,
        platform: platform::PlatformMapping,
    ) -> Self {
        Self {
            ptr,
            len,
            read_only,
            platform,
        }
    }

    /// Devuelve una vista de solo lectura sobre los bytes mapeados.
    pub fn as_slice(&self) -> &[u8] {
        // SAFETY: `ptr` apunta a una región mapeada válida de `len` bytes
        // mientras `self` esté vivo (y el desmapeo solo ocurre en `Drop`).
        unsafe { slice::from_raw_parts(self.ptr, self.len) }
    }

    /// Devuelve una vista mutable sobre los bytes mapeados si no es de solo lectura.
    pub fn as_mut_slice(&mut self) -> Result<&mut [u8], PalError> {
        if self.read_only {
            return Err(PalError::ReadOnlyMapping);
        }
        // SAFETY: `read_only` es `false`, `&mut self` garantiza acceso exclusivo
        // y `ptr` es válido para lectura/escritura durante `len` bytes.
        Ok(unsafe { slice::from_raw_parts_mut(self.ptr, self.len) })
    }

    /// Puntero base inmutable de la región mapeada.
    pub fn as_ptr(&self) -> *const u8 {
        self.ptr
    }

    /// Longitud en bytes de la región mapeada.
    pub fn len(&self) -> usize {
        self.len
    }

    /// Indica si la región tiene longitud cero.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Indica si la región fue mapeada en modo de solo lectura.
    pub fn is_read_only(&self) -> bool {
        self.read_only
    }
}

impl fmt::Debug for MappedRegion {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MappedRegion")
            .field("ptr", &self.ptr)
            .field("len", &self.len)
            .field("read_only", &self.read_only)
            .finish()
    }
}

impl Drop for MappedRegion {
    fn drop(&mut self) {
        if !self.ptr.is_null() {
            platform::unmap_region(self.ptr, self.len, &mut self.platform);
            self.ptr = std::ptr::null_mut();
        }
    }
}

// SAFETY: `MappedRegion` posee de forma exclusiva la vista mapeada y sus
// descriptores del SO; el acceso mutable exige `&mut self`, y las operaciones
// de liberación del SO (`UnmapViewOfFile`/`CloseHandle` en Windows y `munmap`
// en Unix) son seguras al ejecutarse desde otro hilo.
unsafe impl Send for MappedRegion {}

// SAFETY: `&MappedRegion` solo expone lectura (`as_slice`), puntero inmutable
// (`as_ptr`), metadatos y sincronización de solo lectura sobre la vista.
// La mutación exige `&mut self`, evitando carreras de datos en Rust seguro.
unsafe impl Sync for MappedRegion {}

/// Identificador opaco de un módulo dinámico cargado en tiempo de ejecución.
pub struct DynamicHandle {
    raw: *mut c_void,
    path: PathBuf,
}

impl DynamicHandle {
    pub(crate) fn new(raw: *mut c_void, path: PathBuf) -> Self {
        Self { raw, path }
    }

    /// Ruta del módulo dinámico cargado.
    pub fn path(&self) -> &Path {
        &self.path
    }

    pub(crate) fn as_raw(&self) -> *mut c_void {
        self.raw
    }

    pub(crate) fn take_raw(&mut self) -> *mut c_void {
        std::mem::replace(&mut self.raw, std::ptr::null_mut())
    }
}

impl fmt::Debug for DynamicHandle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DynamicHandle")
            .field("path", &self.path)
            .field("loaded", &(!self.raw.is_null()))
            .finish()
    }
}

impl Drop for DynamicHandle {
    fn drop(&mut self) {
        let raw = self.take_raw();
        if !raw.is_null() {
            let _ = platform::unload_module_raw(raw);
        }
    }
}

// SAFETY: Los manejadores de módulos dinámicos (`HMODULE` en Windows y el
// puntero opaco de `dlopen` en Unix) representan referencias gestionadas por el
// cargador del proceso y pueden transferirse o consultarse de forma segura
// entre hilos; la descarga consume `DynamicHandle` por valor o ocurre en `Drop`.
unsafe impl Send for DynamicHandle {}
unsafe impl Sync for DynamicHandle {}

/// Patrón esperado de acceso sobre una región mapeada para hints al kernel.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AccessPattern {
    /// Sin patrón especial de acceso.
    Normal,
    /// Lectura o escritura secuencial de principio a fin.
    Sequential,
    /// Acceso aleatorio a páginas no contiguas.
    Random,
    /// Se prevé lectura inmediata; sugiere prefetch al sistema operativo.
    WillNeed,
}

/// Perfil nativo para emitir archivos objeto compatibles con el toolchain del host.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NativeObjectProfile {
    /// Extensión estándar del archivo objeto sin punto (`o`, `obj`).
    pub object_extension: &'static str,
    /// Indica si debe emitirse código independiente de posición (PIC).
    pub position_independent: bool,
}

/// Límite superior (64 MiB) para aplicar prefetch automático al mapear en solo lectura.
pub(crate) const WILLNEED_PREFETCH_LIMIT: usize = 64 * 1024 * 1024;

/// Devuelve el enlazador explícito configurado en `BLODUS_LINKER`, si no está vacío.
pub(crate) fn linker_override() -> Option<String> {
    std::env::var("BLODUS_LINKER")
        .ok()
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty())
}

/// Abstracción de memoria mapeada persistente (Zero-Load).
pub trait PlatformMemory {
    /// Mapea un archivo de estado directamente a RAM (Zero-Load).
    /// Linux/macOS: mmap | Windows: CreateFileMapping + MapViewOfFile
    fn map_snapshot(path: &std::path::Path, read_only: bool) -> Result<MappedRegion, PalError>;
    /// Sincroniza con disco las páginas modificadas de una región mapeada.
    fn flush_snapshot(region: &MappedRegion) -> Result<(), PalError>;
    /// Informa al kernel del patrón de acceso esperado sobre toda la región mapeada.
    fn advise(region: &MappedRegion, pattern: AccessPattern) -> Result<(), PalError>;
    /// Sincroniza con disco únicamente el rango `[offset, offset + len)` de una región mapeada.
    fn flush_snapshot_range(
        region: &MappedRegion,
        offset: usize,
        len: usize,
    ) -> Result<(), PalError>;
}

/// Abstracción del toolchain nativo para emisión y enlazado de archivos objeto.
pub trait PlatformToolchain {
    /// Devuelve el perfil nativo de archivos objeto para la plataforma anfitriona.
    fn native_object_profile() -> NativeObjectProfile;
    /// Enlaza uno o varios archivos objeto en un ejecutable nativo en `output`.
    fn link_executable(objects: &[&Path], output: &Path) -> Result<(), PalError>;
}

/// Abstracción de carga y descarga de módulos nativos para hot-patching.
pub trait PlatformHotPatch {
    /// Carga un módulo compilado (.so / .dylib / .dll) respetando W^X.
    fn load_module(path: &std::path::Path) -> Result<DynamicHandle, PalError>;
    /// Resuelve la dirección de un símbolo exportado por nombre en `handle`.
    ///
    /// # Safety
    /// El puntero devuelto corresponde directamente a la dirección del símbolo en
    /// el módulo cargado (no a una indirección). El llamador debe garantizar que
    /// el tipo `T`, la convención de llamada (en caso de funciones) y el tiempo
    /// de vida respecto a `handle` coinciden exactamente con el símbolo nativo.
    unsafe fn resolve_symbol<T>(
        &self,
        handle: &DynamicHandle,
        name: &str,
    ) -> Result<*const T, PalError>;
    /// Descarga explícitamente un módulo previamente cargado.
    fn unload_module(handle: DynamicHandle) -> Result<(), PalError>;
}

/// Utilidades de sistema operativo y operaciones atómicas de E/S.
pub trait PlatformSystem {
    /// Devuelve el tamaño de página de memoria virtual del sistema en bytes.
    fn page_size() -> usize;
    /// Devuelve la extensión estándar de bibliotecas dinámicas sin punto (`dll`, `so`, `dylib`).
    fn dynamic_lib_extension() -> &'static str;
    /// Escribe `data` en `path` de forma atómica mediante archivo temporal y reemplazo.
    fn atomic_write_file(path: &std::path::Path, data: &[u8]) -> Result<(), PalError>;
}

/// Implementación nativa de las interfaces PAL para el sistema operativo anfitrión.
#[derive(Debug, Default, Clone, Copy)]
pub struct NativePal;

impl PlatformMemory for NativePal {
    fn map_snapshot(path: &Path, read_only: bool) -> Result<MappedRegion, PalError> {
        platform::map_snapshot(path, read_only)
    }

    fn flush_snapshot(region: &MappedRegion) -> Result<(), PalError> {
        if region.is_read_only() {
            return Ok(());
        }
        platform::flush_snapshot(region)
    }

    fn advise(region: &MappedRegion, pattern: AccessPattern) -> Result<(), PalError> {
        platform::advise(region, pattern)
    }

    fn flush_snapshot_range(
        region: &MappedRegion,
        offset: usize,
        len: usize,
    ) -> Result<(), PalError> {
        if region.is_read_only() {
            return Ok(());
        }
        let end = offset.checked_add(len).ok_or_else(|| {
            PalError::InvalidRange(format!(
                "range overflow: offset={offset}, len={len}, mapping_len={}",
                region.len()
            ))
        })?;
        if end > region.len() {
            return Err(PalError::InvalidRange(format!(
                "range [{offset}, {end}) exceeds mapping length {}",
                region.len()
            )));
        }
        if len == 0 {
            return Ok(());
        }
        platform::flush_snapshot_range(region, offset, len)
    }
}

impl PlatformToolchain for NativePal {
    fn native_object_profile() -> NativeObjectProfile {
        platform::native_object_profile()
    }

    fn link_executable(objects: &[&Path], output: &Path) -> Result<(), PalError> {
        platform::link_executable(objects, output)
    }
}

impl PlatformHotPatch for NativePal {
    fn load_module(path: &Path) -> Result<DynamicHandle, PalError> {
        platform::load_module(path)
    }

    unsafe fn resolve_symbol<T>(
        &self,
        handle: &DynamicHandle,
        name: &str,
    ) -> Result<*const T, PalError> {
        // SAFETY: Las invariantes son delegadas al llamador por el contrato de
        // `PlatformHotPatch::resolve_symbol`.
        let ptr = unsafe { platform::resolve_symbol(handle, name)? };
        Ok(ptr.cast::<T>())
    }

    fn unload_module(mut handle: DynamicHandle) -> Result<(), PalError> {
        let raw = handle.take_raw();
        if raw.is_null() {
            return Ok(());
        }
        platform::unload_module_raw(raw)
    }
}

impl PlatformSystem for NativePal {
    fn page_size() -> usize {
        platform::page_size()
    }

    fn dynamic_lib_extension() -> &'static str {
        platform::dynamic_lib_extension()
    }

    fn atomic_write_file(path: &Path, data: &[u8]) -> Result<(), PalError> {
        if path.as_os_str().is_empty() {
            return Err(PalError::InvalidPath("destination path is empty".into()));
        }
        let tmp_path = write_synced_temp_file(path, data)?;
        if let Err(err) = platform::atomic_replace_file(&tmp_path, path) {
            let _ = std::fs::remove_file(&tmp_path);
            return Err(err);
        }
        Ok(())
    }
}

/// Crea un archivo temporal en el mismo directorio que `target`, escribe `data`
/// y sincroniza los buffers antes de devolver la ruta temporal.
pub(crate) fn write_synced_temp_file(target: &Path, data: &[u8]) -> Result<PathBuf, PalError> {
    let parent = match target.parent() {
        Some(dir) if !dir.as_os_str().is_empty() => dir,
        _ => Path::new("."),
    };
    let file_name = target
        .file_name()
        .ok_or_else(|| PalError::InvalidPath("destination path has no file name".into()))?
        .to_string_lossy();

    let (tmp_path, mut tmp_file) = create_unique_temp_file(parent, &file_name)?;
    let write_result = tmp_file.write_all(data).and_then(|()| tmp_file.sync_all());
    drop(tmp_file);
    if let Err(err) = write_result {
        let _ = std::fs::remove_file(&tmp_path);
        return Err(PalError::Io(err));
    }
    Ok(tmp_path)
}

fn create_unique_temp_file(parent: &Path, base_name: &str) -> Result<(PathBuf, File), PalError> {
    let pid = std::process::id();
    for _ in 0..16 {
        let seq = TEMP_FILE_COUNTER.fetch_add(1, Ordering::Relaxed);
        let tmp_name = format!(".{base_name}.blodus_tmp_{pid}_{seq}");
        let tmp_path = parent.join(tmp_name);
        match OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&tmp_path)
        {
            Ok(file) => return Ok((tmp_path, file)),
            Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(err) => return Err(PalError::Io(err)),
        }
    }
    Err(PalError::Io(std::io::Error::new(
        std::io::ErrorKind::AlreadyExists,
        "failed to create unique temporary file",
    )))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use std::sync::atomic::{AtomicU64, Ordering};

    static TEST_COUNTER: AtomicU64 = AtomicU64::new(0);

    struct TempDirGuard(PathBuf);

    impl TempDirGuard {
        fn new(label: &str) -> Self {
            let seq = TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
            let dir = std::env::temp_dir().join(format!(
                "blodus_pal_test_{}_{}_{}",
                label,
                std::process::id(),
                seq
            ));
            let _ = fs::remove_dir_all(&dir);
            fs::create_dir_all(&dir).expect("create temp test dir");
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

    #[test]
    fn identifies_crate() {
        assert_eq!(CRATE_NAME, "blodus-pal");
    }

    #[test]
    fn read_only_snapshot_reads_exact_bytes() {
        let dir = TempDirGuard::new("ro_read");
        let file_path = dir.path().join("snapshot.bin");
        let expected = b"blodus-zero-load-snapshot-0123456789";
        fs::write(&file_path, expected).expect("write snapshot");

        let region = NativePal::map_snapshot(&file_path, true).expect("map read-only");
        assert!(region.is_read_only());
        assert!(!region.is_empty());
        assert_eq!(region.len(), expected.len());
        assert_eq!(region.as_slice(), expected);
        assert_eq!(
            unsafe { slice::from_raw_parts(region.as_ptr(), region.len()) },
            expected
        );
        NativePal::flush_snapshot(&region).expect("flush on read-only succeeds as no-op");
    }

    #[test]
    fn read_write_snapshot_mutates_flushes_and_persists() {
        let dir = TempDirGuard::new("rw_flush");
        let file_path = dir.path().join("state.bin");
        fs::write(&file_path, b"AAAAAAAA").expect("write initial state");

        {
            let mut region = NativePal::map_snapshot(&file_path, false).expect("map read-write");
            assert!(!region.is_read_only());
            let bytes = region.as_mut_slice().expect("mutable slice");
            bytes.copy_from_slice(b"BLODUS!!");
            NativePal::flush_snapshot(&region).expect("flush snapshot");
        }

        let persisted = fs::read(&file_path).expect("re-read persisted state");
        assert_eq!(persisted, b"BLODUS!!");
    }

    #[test]
    fn as_mut_slice_rejects_read_only_mapping() {
        let dir = TempDirGuard::new("ro_mut_err");
        let file_path = dir.path().join("ro.bin");
        fs::write(&file_path, b"immutable").expect("write file");

        let mut region = NativePal::map_snapshot(&file_path, true).expect("map read-only");
        let err = region
            .as_mut_slice()
            .expect_err("mutating read-only mapping must fail");
        assert!(matches!(err, PalError::ReadOnlyMapping));
    }

    #[test]
    fn empty_and_missing_files_return_expected_errors() {
        let dir = TempDirGuard::new("edge_files");
        let empty_path = dir.path().join("empty.bin");
        fs::write(&empty_path, b"").expect("create empty file");

        let empty_err =
            NativePal::map_snapshot(&empty_path, true).expect_err("empty file must fail");
        assert!(matches!(empty_err, PalError::EmptyFile));

        let missing_path = dir.path().join("does_not_exist.bin");
        let missing_err =
            NativePal::map_snapshot(&missing_path, true).expect_err("missing file must fail");
        assert!(matches!(missing_err, PalError::Io(_)));
    }

    #[test]
    fn os_utilities_report_valid_values_and_atomic_write_works() {
        let page_size = NativePal::page_size();
        assert!(page_size >= 4096);
        assert!(page_size.is_power_of_two());

        let ext = NativePal::dynamic_lib_extension();
        #[cfg(target_os = "windows")]
        assert_eq!(ext, "dll");
        #[cfg(target_os = "linux")]
        assert_eq!(ext, "so");
        #[cfg(target_os = "macos")]
        assert_eq!(ext, "dylib");

        let dir = TempDirGuard::new("atomic_write");
        let target = dir.path().join("config.bin");
        NativePal::atomic_write_file(&target, b"first-version").expect("initial atomic write");
        assert_eq!(fs::read(&target).expect("read first"), b"first-version");

        NativePal::atomic_write_file(&target, b"second-version-longer")
            .expect("overwrite atomic write");
        assert_eq!(
            fs::read(&target).expect("read second"),
            b"second-version-longer"
        );
    }

    #[cfg(target_os = "windows")]
    #[test]
    fn hot_patch_loads_kernel32_resolves_pid_and_handles_errors() {
        let pal = NativePal;
        let handle = NativePal::load_module(Path::new("kernel32.dll")).expect("load kernel32.dll");
        assert_eq!(handle.path(), Path::new("kernel32.dll"));

        let sym_ptr: *const () = unsafe { pal.resolve_symbol(&handle, "GetCurrentProcessId") }
            .expect("resolve GetCurrentProcessId");
        // SAFETY: `GetCurrentProcessId` en `kernel32.dll` tiene la firma
        // `extern "system" fn() -> u32` y `handle` permanece cargado.
        let get_current_pid: extern "system" fn() -> u32 = unsafe { std::mem::transmute(sym_ptr) };
        assert_eq!(get_current_pid(), std::process::id());

        let missing_sym =
            unsafe { pal.resolve_symbol::<()>(&handle, "BlodusNonExistentSymbol_XYZ") }
                .expect_err("missing symbol must fail");
        assert!(matches!(missing_sym, PalError::SymbolNotFound(_)));

        NativePal::unload_module(handle).expect("unload kernel32.dll");

        let missing_lib =
            NativePal::load_module(Path::new("blodus_nonexistent_library_987654.dll"))
                .expect_err("missing library must fail");
        assert!(matches!(missing_lib, PalError::ModuleLoad(_)));
    }

    #[test]
    fn advise_accepts_read_only_and_read_write_mappings() {
        let dir = TempDirGuard::new("advise");
        let file_path = dir.path().join("advise.bin");
        fs::write(&file_path, vec![0x5Au8; 8192]).expect("write file");

        let ro = NativePal::map_snapshot(&file_path, true).expect("map read-only");
        for pattern in [
            AccessPattern::Normal,
            AccessPattern::Sequential,
            AccessPattern::Random,
            AccessPattern::WillNeed,
        ] {
            NativePal::advise(&ro, pattern).expect("advise on read-only mapping");
        }

        let rw = NativePal::map_snapshot(&file_path, false).expect("map read-write");
        for pattern in [
            AccessPattern::Normal,
            AccessPattern::Sequential,
            AccessPattern::Random,
            AccessPattern::WillNeed,
        ] {
            NativePal::advise(&rw, pattern).expect("advise on read-write mapping");
        }
    }

    #[test]
    fn flush_snapshot_range_persists_validates_bounds_and_skips_read_only() {
        let dir = TempDirGuard::new("flush_range");
        let file_path = dir.path().join("range.bin");
        fs::write(&file_path, vec![b'A'; 16]).expect("write file");

        {
            let mut rw = NativePal::map_snapshot(&file_path, false).expect("map read-write");
            rw.as_mut_slice().expect("mutable")[4..10].copy_from_slice(b"BLODUS");
            NativePal::flush_snapshot_range(&rw, 4, 6).expect("flush partial range");
            NativePal::flush_snapshot_range(&rw, 16, 0).expect("empty range at end is no-op");

            let oob = NativePal::flush_snapshot_range(&rw, 12, 8)
                .expect_err("out-of-bounds range must fail");
            assert!(matches!(oob, PalError::InvalidRange(_)));

            let overflow = NativePal::flush_snapshot_range(&rw, usize::MAX, 1)
                .expect_err("overflow range must fail");
            assert!(matches!(overflow, PalError::InvalidRange(_)));
        }

        let persisted = fs::read(&file_path).expect("re-read file");
        assert_eq!(&persisted[4..10], b"BLODUS");

        let ro = NativePal::map_snapshot(&file_path, true).expect("map read-only");
        NativePal::flush_snapshot_range(&ro, 0, 4).expect("flush range on read-only is no-op");
    }

    #[test]
    fn native_object_profile_matches_host_format() {
        let profile = NativePal::native_object_profile();
        #[cfg(target_os = "windows")]
        {
            assert_eq!(profile.object_extension, "obj");
            assert!(!profile.position_independent);
        }
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            assert_eq!(profile.object_extension, "o");
            assert!(profile.position_independent);
        }
    }
}
