//! Errores estructurados del backend transpilador HIR -> Rust.

use std::fmt;

use blodus_ast::{Diagnostic, DiagnosticPhase, Span};

/// Errores producidos durante la generación o compilación de código Rust.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CodegenError {
    /// Construcción del HIR aún no soportada por el backend MVP.
    Unsupported(String),
    /// `rustc` falló al compilar el código Rust generado.
    CompileFailed(String),
    /// Error de entrada/salida al escribir fuentes temporales o invocar `rustc`.
    Io(String),
}

impl CodegenError {
    /// Convierte el error a un `Diagnostic` estructurado compatible con `--format=json`.
    pub fn to_diagnostic(&self, file: &str) -> Diagnostic {
        let code = match self {
            Self::Unsupported(_) => "E6001",
            Self::CompileFailed(_) => "E6002",
            Self::Io(_) => "E6003",
        };
        Diagnostic::error(
            DiagnosticPhase::Codegen,
            code,
            Span::synthetic(file),
            self.to_string(),
        )
    }
}

impl fmt::Display for CodegenError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unsupported(msg) => {
                write!(f, "Construcción no soportada por codegen Rust: {msg}")
            }
            Self::CompileFailed(msg) => write!(f, "Falló la compilación con rustc: {msg}"),
            Self::Io(msg) => write!(f, "Error de E/S en codegen Rust: {msg}"),
        }
    }
}

impl std::error::Error for CodegenError {}
