//! Errores estructurados del Grafo de Memoria Semántica (SMG).

use std::fmt;

use blodus_ast::{Diagnostic, DiagnosticPhase, Span};
use blodus_hir::NodeId;

/// Errores producidos al consultar o persistir el SMG.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SmgError {
    NodeNotFound(NodeId),
    Storage(String),
    CorruptRecord(String),
}

impl SmgError {
    /// Convierte el error a un `Diagnostic` estructurado compatible con `--format=json`.
    pub fn to_diagnostic(&self, file: &str) -> Diagnostic {
        match self {
            Self::NodeNotFound(id) => Diagnostic::error(
                DiagnosticPhase::Smg,
                "E5001",
                Span::synthetic(file),
                self.to_string(),
            )
            .with_node_id(id.as_str()),
            Self::Storage(_) => Diagnostic::error(
                DiagnosticPhase::Smg,
                "E5002",
                Span::synthetic(file),
                self.to_string(),
            ),
            Self::CorruptRecord(_) => Diagnostic::error(
                DiagnosticPhase::Smg,
                "E5003",
                Span::synthetic(file),
                self.to_string(),
            ),
        }
    }
}

impl fmt::Display for SmgError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NodeNotFound(id) => {
                write!(
                    f,
                    "Nodo '{id}' no encontrado en el Grafo de Memoria Semántica"
                )
            }
            Self::Storage(msg) => write!(f, "Error de almacenamiento del SMG: {msg}"),
            Self::CorruptRecord(msg) => write!(f, "Registro corrupto en la caché del SMG: {msg}"),
        }
    }
}

impl std::error::Error for SmgError {}
