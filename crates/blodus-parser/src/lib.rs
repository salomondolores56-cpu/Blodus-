//! Parser recursivo descendente con recuperación de errores de Blodus.

pub mod parser;

#[cfg(test)]
mod tests;

pub use parser::{parse, ParseResult, Parser};

/// Identificador canónico de este crate dentro del workspace.
pub const CRATE_NAME: &str = "blodus-parser";
