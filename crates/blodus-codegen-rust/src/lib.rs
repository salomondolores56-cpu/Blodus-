//! Backend MVP de Blodus (transpilador Blodus -> Rust).

pub mod compile;
pub mod emit;
pub mod error;

#[cfg(test)]
mod tests;

pub use compile::{compile_rust_source, CrateType};
pub use emit::{generate_rust, generate_rust_with_options, CodegenOptions};
pub use error::CodegenError;

/// Identificador canónico de este crate dentro del workspace.
pub const CRATE_NAME: &str = "blodus-codegen-rust";
