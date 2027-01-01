//! Errores estructurados del backend nativo Cranelift.

use std::fmt;

use blodus_ast::{Diagnostic, DiagnosticPhase, Span};
use blodus_pal::PalError;

/// Errores producidos durante el lowering, la compilación JIT/AOT o el enlazado con Cranelift.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CraneliftError {
    /// Construcción del HIR aún no soportada por el backend Cranelift.
    Unsupported(String),
    /// Error de tipos o mutabilidad detectado durante el lowering.
    Type(String),
    /// Error interno de Cranelift o del verificador de IR/módulo.
    Codegen(String),
    /// Error al enlazar el archivo objeto nativo mediante `blodus-pal`.
    Link(String),
    /// Error de entrada/salida al leer o escribir artefactos objeto/ejecutables.
    Io(String),
}

impl CraneliftError {
    /// Convierte el error en un `Diagnostic` estructurado compatible con `--format=json`.
    pub fn to_diagnostic(&self, file: &str) -> Diagnostic {
        let code = match self {
            Self::Unsupported(_) => "E6001",
            Self::Type(_) => "E6101",
            Self::Codegen(_) => "E6102",
            Self::Link(_) => "E6103",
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

impl fmt::Display for CraneliftError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unsupported(msg) => {
                write!(f, "Construcción no soportada por backend Cranelift: {msg}")
            }
            Self::Type(msg) => write!(f, "Error de tipos en backend Cranelift: {msg}"),
            Self::Codegen(msg) => write!(f, "Error de compilación Cranelift: {msg}"),
            Self::Link(msg) => write!(f, "Error de enlazado nativo: {msg}"),
            Self::Io(msg) => write!(f, "Error de E/S en backend Cranelift: {msg}"),
        }
    }
}

impl std::error::Error for CraneliftError {}

impl From<PalError> for CraneliftError {
    fn from(err: PalError) -> Self {
        Self::Link(err.to_string())
    }
}
