//! Tipos escalares soportados por el backend Cranelift y resolución de alias desde HIR.
//!
//! # EXTENSION POINT (Parte 2): punteros y slices
//!
//! Para añadir punteros (`*const T` / `*mut T`) o slices (`&[T]` / `&str`) en la Parte 2:
//! 1. Amplíe `ScalarTy` (o introduzca un enum hermano `IrTy` que envuelva `ScalarTy`) con
//!    variantes como `Ptr` (representada con `pointer_type`, el mismo ancho que `Isize`/`Usize`)
//!    y `Slice` (par `(ptr: pointer_type, len: pointer_type)`).
//! 2. Extienda `resolve_type_expr` para mapear referencias `read`/`write`, punteros y slices
//!    sin romper los tipos escalares actuales.
//! 3. Reutilice `FunctionLowerer::pointer_type()` en `lower.rs` para garantizar el ancho correcto
//!    en cualquier arquitectura soportada.

use blodus_ast::{BaseType, TypeExpr};
use blodus_hir::{HirModule, HirNodeKind, NodeId};
use cranelift_codegen::ir::{types as clif_types, Type};

use crate::error::CraneliftError;

const MAX_ALIAS_DEPTH: usize = 16;

/// Tipos escalares rebajados directamente a tipos enteros primitivos de Cranelift IR.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ScalarTy {
    Bool,
    I8,
    I16,
    I32,
    I64,
    Isize,
    U8,
    U16,
    U32,
    U64,
    Usize,
}

impl ScalarTy {
    /// Devuelve `true` para enteros con signo.
    pub fn is_signed(self) -> bool {
        matches!(
            self,
            Self::I8 | Self::I16 | Self::I32 | Self::I64 | Self::Isize
        )
    }

    /// Devuelve `true` para todos los tipos enteros (excluye `bool`).
    pub fn is_integer(self) -> bool {
        self != Self::Bool
    }

    /// Anchura en bits del tipo dada la anchura de puntero del target (`32` o `64`).
    pub fn bits(self, ptr_bits: u32) -> u32 {
        match self {
            Self::Bool | Self::I8 | Self::U8 => 8,
            Self::I16 | Self::U16 => 16,
            Self::I32 | Self::U32 => 32,
            Self::I64 | Self::U64 => 64,
            Self::Isize | Self::Usize => ptr_bits,
        }
    }

    /// Convierte el tipo escalar en su tipo correspondiente de Cranelift IR.
    ///
    /// `bool` se representa como `i8` (`0` o `1`); `isize`/`usize` usan `pointer_type`.
    pub fn clif_type(self, pointer_type: Type) -> Type {
        match self {
            Self::Bool | Self::I8 | Self::U8 => clif_types::I8,
            Self::I16 | Self::U16 => clif_types::I16,
            Self::I32 | Self::U32 => clif_types::I32,
            Self::I64 | Self::U64 => clif_types::I64,
            Self::Isize | Self::Usize => pointer_type,
        }
    }

    /// Nombre canónico del tipo en Blodus.
    pub fn name(self) -> &'static str {
        match self {
            Self::Bool => "bool",
            Self::I8 => "i8",
            Self::I16 => "i16",
            Self::I32 => "i32",
            Self::I64 => "i64",
            Self::Isize => "isize",
            Self::U8 => "u8",
            Self::U16 => "u16",
            Self::U32 => "u32",
            Self::U64 => "u64",
            Self::Usize => "usize",
        }
    }

    /// Traduce un nombre primitivo de Blodus a `ScalarTy`.
    pub fn from_builtin_name(name: &str) -> Option<Self> {
        match name {
            "bool" => Some(Self::Bool),
            "i8" => Some(Self::I8),
            "i16" => Some(Self::I16),
            "i32" => Some(Self::I32),
            "i64" => Some(Self::I64),
            "isize" => Some(Self::Isize),
            "u8" => Some(Self::U8),
            "u16" => Some(Self::U16),
            "u32" => Some(Self::U32),
            "u64" => Some(Self::U64),
            "usize" => Some(Self::Usize),
            _ => None,
        }
    }
}

/// Resuelve una expresión de tipo HIR/AST a `ScalarTy`, siguiendo alias nominales.
///
/// Los predicados de refinamiento `where ...` se ignoran explícitamente (proof erasure).
pub fn resolve_type_expr(
    ty: &TypeExpr,
    hir: &HirModule,
    caller_mod: Option<&str>,
) -> Result<ScalarTy, CraneliftError> {
    if ty.access.is_some() {
        return Err(CraneliftError::Unsupported(
            "parámetros read/write (referencias) pendientes: Parte 2".to_string(),
        ));
    }
    resolve_type_name(&ty.name, hir, caller_mod, 0)
}

fn resolve_type_name(
    name: &str,
    hir: &HirModule,
    caller_mod: Option<&str>,
    depth: usize,
) -> Result<ScalarTy, CraneliftError> {
    if depth > MAX_ALIAS_DEPTH {
        return Err(CraneliftError::Type(format!(
            "ciclo o anidamiento excesivo al resolver el alias de tipo '{name}'"
        )));
    }

    if let Some(scalar) = ScalarTy::from_builtin_name(name) {
        return Ok(scalar);
    }

    let lookup_id = caller_mod
        .map(|m| NodeId::new(format!("{m}::{name}")))
        .filter(|id| hir.nodes.contains_key(id))
        .or_else(|| {
            let top = NodeId::new(name);
            hir.nodes.contains_key(&top).then_some(top)
        });

    if let Some(id) = lookup_id {
        if let Some(node) = hir.get(&id) {
            if let HirNodeKind::Type(decl) = &node.kind {
                return match &decl.base_type {
                    BaseType::Named(base) => {
                        resolve_type_name(base, hir, node.hot_module.as_deref(), depth + 1)
                    }
                    BaseType::Struct(_) => Err(CraneliftError::Unsupported(format!(
                        "tipo struct '{name}' aún no soportado en backend Cranelift"
                    ))),
                };
            }
        }
    }

    Err(CraneliftError::Unsupported(format!(
        "tipo '{name}' aún no soportado en backend Cranelift"
    )))
}
