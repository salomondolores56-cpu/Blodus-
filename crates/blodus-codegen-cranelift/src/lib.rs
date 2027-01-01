//! Backend nativo de Blodus basado en Cranelift (JIT en memoria y emisión AOT de objetos).
//!
//! Este crate rebaja directamente el HIR de Blodus a Cranelift IR (CLIF) sin pasar por `rustc`,
//! compartiendo el mismo núcleo de lowering entre `cranelift-jit` y `cranelift-object`.
//! La detección del formato de objeto nativo y el enlazado final se delegan íntegramente a
//! `blodus-pal` mediante `PlatformToolchain`.

pub mod aot;
pub mod error;
pub mod jit;
pub mod lower;
pub mod runtime;
pub mod types;

#[cfg(test)]
mod tests;

pub use aot::{build_executable, emit_object, link_executable, object_file_extension, ObjectKind};
pub use error::CraneliftError;
pub use jit::{run_main_jit, run_main_jit_with_stdout, JitProgram, JitValue};
pub use lower::CompileMode;
pub use runtime::{register_runtime_symbols, RuntimeRegistry, RuntimeSymbol};
pub use types::{
    compute_enum_layout, compute_struct_layout, compute_type_layout, EnumLayout, FieldLayout, IrTy,
    ScalarTy, StructLayout, TypeLayout, VariantLayout,
};

/// Identificador canónico de este crate dentro del workspace.
pub const CRATE_NAME: &str = "blodus-codegen-cranelift";
