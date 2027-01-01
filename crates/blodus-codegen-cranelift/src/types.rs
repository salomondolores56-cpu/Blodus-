//! Tipos escalares y compuestos soportados por el backend Cranelift y resolución de alias.

use blodus_ast::{AccessMode, BaseType, TypeExpr};
use blodus_hir::{HirModule, HirNodeKind, NodeId};
use cranelift_codegen::ir::{types as clif_types, AbiParam, Type};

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

/// Tipos completos manipulados en el lowering a Cranelift IR.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum IrTy {
    /// Tipo escalar primitivo (1 parámetro/valor SSA).
    Scalar(ScalarTy),
    /// Slice de cadena UTF-8 inmutable (`(ptr: pointer_type, len: i64)`).
    Str,
    /// Slice tipado de elementos escalares (`(ptr: pointer_type, len: i64)`).
    Slice(ScalarTy),
}

impl IrTy {
    /// Devuelve `true` si es un tipo escalar primitivo.
    pub fn is_scalar(self) -> bool {
        matches!(self, Self::Scalar(_))
    }

    /// Extrae el `ScalarTy` subyacente cuando aplica.
    pub fn as_scalar(self) -> Option<ScalarTy> {
        match self {
            Self::Scalar(s) => Some(s),
            Self::Str | Self::Slice(_) => None,
        }
    }

    /// Devuelve `true` para tipos fat-pointer `(ptr, len)` (`str` o `[T]`).
    pub fn is_fat(self) -> bool {
        matches!(self, Self::Str | Self::Slice(_))
    }

    /// Nombre legible del tipo para diagnósticos.
    pub fn name(self) -> String {
        match self {
            Self::Scalar(s) => s.name().to_string(),
            Self::Str => "str".to_string(),
            Self::Slice(elem) => format!("[{}]", elem.name()),
        }
    }

    /// Añade los parámetros ABI correspondientes en Cranelift (`1` para escalar, `2` para fat-ptr).
    pub fn push_abi_params(self, pointer_type: Type, out: &mut Vec<AbiParam>) {
        match self {
            Self::Scalar(s) => out.push(AbiParam::new(s.clif_type(pointer_type))),
            Self::Str | Self::Slice(_) => {
                out.push(AbiParam::new(pointer_type));
                out.push(AbiParam::new(clif_types::I64));
            }
        }
    }
}

/// Resuelve una expresión de tipo HIR/AST a `IrTy`, siguiendo alias nominales.
///
/// Los predicados de refinamiento `where ...` se ignoran explícitamente (proof erasure).
pub fn resolve_type_expr(
    ty: &TypeExpr,
    hir: &HirModule,
    caller_mod: Option<&str>,
) -> Result<IrTy, CraneliftError> {
    if let Some(elem) = ty.slice_elem() {
        let resolved_elem = resolve_type_expr(elem, hir, caller_mod)?;
        let Some(elem_scalar) = resolved_elem.as_scalar() else {
            return Err(CraneliftError::Unsupported(format!(
                "elementos de slice de tipo '{}' aún no soportados en backend Cranelift",
                resolved_elem.name()
            )));
        };
        return Ok(IrTy::Slice(elem_scalar));
    }

    if ty.name == "str" {
        if ty.access == Some(AccessMode::Write) {
            return Err(CraneliftError::Type(
                "el tipo 'str' es inmutable y no admite acceso 'write'".to_string(),
            ));
        }
        return Ok(IrTy::Str);
    }

    let resolved = resolve_type_name(&ty.name, hir, caller_mod, 0)?;
    if ty.access.is_some() && !matches!(resolved, IrTy::Slice(_) | IrTy::Str) {
        return Err(CraneliftError::Unsupported(
            "parámetros read/write sobre tipos no-slice aún no soportados en backend Cranelift"
                .to_string(),
        ));
    }
    if ty.access == Some(AccessMode::Write) && resolved == IrTy::Str {
        return Err(CraneliftError::Type(
            "el tipo 'str' es inmutable y no admite acceso 'write'".to_string(),
        ));
    }
    Ok(resolved)
}

fn resolve_type_name(
    name: &str,
    hir: &HirModule,
    caller_mod: Option<&str>,
    depth: usize,
) -> Result<IrTy, CraneliftError> {
    if depth > MAX_ALIAS_DEPTH {
        return Err(CraneliftError::Type(format!(
            "ciclo o anidamiento excesivo al resolver el alias de tipo '{name}'"
        )));
    }

    if name == "str" {
        return Ok(IrTy::Str);
    }

    if let Some(scalar) = ScalarTy::from_builtin_name(name) {
        return Ok(IrTy::Scalar(scalar));
    }

    if let Some(inner) = name.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
        let resolved_elem = resolve_type_name(inner.trim(), hir, caller_mod, depth + 1)?;
        let Some(elem_scalar) = resolved_elem.as_scalar() else {
            return Err(CraneliftError::Unsupported(format!(
                "elementos de slice de tipo '{}' aún no soportados en backend Cranelift",
                resolved_elem.name()
            )));
        };
        return Ok(IrTy::Slice(elem_scalar));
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
