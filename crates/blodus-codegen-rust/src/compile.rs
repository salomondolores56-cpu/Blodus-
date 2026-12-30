//! Invocación de `rustc` para compilar código Rust generado por el transpilador.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::error::CodegenError;

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

/// Tipo de artefacto producido por `rustc`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CrateType {
    Bin,
    Lib,
}

impl CrateType {
    fn as_rustc_arg(self) -> &'static str {
        match self {
            Self::Bin => "bin",
            Self::Lib => "lib",
        }
    }
}

struct TempFileGuard(PathBuf);

impl Drop for TempFileGuard {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

/// Escribe `rust_source` en un archivo temporal y lo compila con `rustc --edition 2021`.
pub fn compile_rust_source(
    rust_source: &str,
    out_path: &Path,
    crate_type: CrateType,
) -> Result<(), CodegenError> {
    if let Some(parent) = out_path.parent() {
        if !parent.as_os_str().is_empty() && !parent.exists() {
            fs::create_dir_all(parent).map_err(|e| {
                CodegenError::Io(format!(
                    "no se pudo crear el directorio '{}': {e}",
                    parent.display()
                ))
            })?;
        }
    }

    let seq = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let tmp_path =
        std::env::temp_dir().join(format!("blodus_codegen_{}_{seq}.rs", std::process::id()));
    let _guard = TempFileGuard(tmp_path.clone());

    fs::write(&tmp_path, rust_source).map_err(|e| {
        CodegenError::Io(format!(
            "no se pudo escribir archivo temporal '{}': {e}",
            tmp_path.display()
        ))
    })?;

    let output = Command::new("rustc")
        .arg("--edition")
        .arg("2021")
        .arg("--crate-type")
        .arg(crate_type.as_rustc_arg())
        .arg("-o")
        .arg(out_path)
        .arg(&tmp_path)
        .output()
        .map_err(|e| CodegenError::Io(format!("no se pudo ejecutar 'rustc': {e}")))?;

    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr).trim().to_string();
        let detail = if stderr.is_empty() {
            String::from_utf8_lossy(&output.stdout).trim().to_string()
        } else {
            stderr
        };
        return Err(CodegenError::CompileFailed(detail));
    }

    Ok(())
}
