//! Tipos escalares y compuestos soportados por el backend Cranelift, resolución de alias
//! y cálculo uniforme de `TypeLayout` (alineación de 8 bytes portable entre plataformas).

use std::collections::BTreeSet;

use blodus_ast::{AccessMode, BaseType, EnumVariant, Field, TypeExpr};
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
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum IrTy {
    /// Tipo escalar primitivo (1 parámetro/valor SSA; 8 bytes en agregados).
    Scalar(ScalarTy),
    /// Slice de cadena UTF-8 inmutable (`(ptr: pointer_type, len: i64)`).
    Str,
    /// Slice tipado de elementos (`(ptr: pointer_type, len: i64)`).
    Slice(Box<IrTy>),
    /// Estructura nominal (`struct` o `type ... = struct { ... }`).
    Struct(NodeId),
    /// Unión etiquetada nominal (`enum`).
    Enum(NodeId),
    /// Tipo opcional integrado (`Option<T>`).
    Option(Box<IrTy>),
    /// Tipo de resultado integrado (`Result<T, E>`).
    Result(Box<IrTy>, Box<IrTy>),
    /// Manejador opaco de asignador bump `Arena` (`pointer_type`).
    Arena,
}

impl IrTy {
    /// Devuelve `true` si es un tipo escalar primitivo.
    pub fn is_scalar(&self) -> bool {
        matches!(self, Self::Scalar(_))
    }

    /// Extrae el `ScalarTy` subyacente cuando aplica.
    pub fn as_scalar(&self) -> Option<ScalarTy> {
        match self {
            Self::Scalar(s) => Some(*s),
            Self::Str
            | Self::Slice(_)
            | Self::Struct(_)
            | Self::Enum(_)
            | Self::Option(_)
            | Self::Result(_, _)
            | Self::Arena => None,
        }
    }

    /// Devuelve `true` para tipos fat-pointer `(ptr, len)` (`str` o `[T]`).
    pub fn is_fat(&self) -> bool {
        matches!(self, Self::Str | Self::Slice(_))
    }

    /// Devuelve `true` para tipos agregados pasados por puntero/stack-slot (`struct`, `enum`, `Option`, `Result`).
    pub fn is_aggregate(&self) -> bool {
        matches!(
            self,
            Self::Struct(_) | Self::Enum(_) | Self::Option(_) | Self::Result(_, _)
        )
    }

    /// Devuelve `true` para tipos devueltos mediante parámetro oculto `sret` (`str`, `[T]`, `struct`, `enum`, `Option`, `Result`).
    pub fn is_sret_return(&self) -> bool {
        matches!(
            self,
            Self::Str
                | Self::Slice(_)
                | Self::Struct(_)
                | Self::Enum(_)
                | Self::Option(_)
                | Self::Result(_, _)
        )
    }

    /// Nombre legible del tipo para diagnósticos.
    pub fn name(&self) -> String {
        match self {
            Self::Scalar(s) => s.name().to_string(),
            Self::Str => "str".to_string(),
            Self::Slice(elem) => format!("[{}]", elem.name()),
            Self::Struct(id) | Self::Enum(id) => id.as_str().to_string(),
            Self::Option(inner) => format!("Option<{}>", inner.name()),
            Self::Result(ok, err) => format!("Result<{}, {}>", ok.name(), err.name()),
            Self::Arena => "Arena".to_string(),
        }
    }

    /// Añade los parámetros ABI correspondientes en Cranelift (`1` para escalar/agregado/arena, `2` para fat-ptr).
    pub fn push_abi_params(&self, pointer_type: Type, out: &mut Vec<AbiParam>) {
        match self {
            Self::Scalar(s) => out.push(AbiParam::new(s.clif_type(pointer_type))),
            Self::Str | Self::Slice(_) => {
                out.push(AbiParam::new(pointer_type));
                out.push(AbiParam::new(clif_types::I64));
            }
            Self::Struct(_)
            | Self::Enum(_)
            | Self::Option(_)
            | Self::Result(_, _)
            | Self::Arena => {
                out.push(AbiParam::new(pointer_type));
            }
        }
    }
}

/// Distribución de un campo dentro de un `StructLayout`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FieldLayout {
    pub name: String,
    pub offset: u32,
    pub ty: IrTy,
}

/// Layout determinista de un `struct` con alineación uniforme a 8 bytes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructLayout {
    pub size: u32,
    pub align: u32,
    pub fields: Vec<FieldLayout>,
}

/// Distribución de una variante dentro de un `EnumLayout`.
///
/// Los offsets de `fields` son relativos al inicio del payload (byte `8` del enum),
/// por lo que el offset absoluto dentro del enum es `8 + field_offset`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VariantLayout {
    pub name: String,
    pub tag: i64,
    pub fields: Vec<(u32, IrTy)>,
}

/// Layout determinista de un `enum`: `[tag: i64 (0..8)] [payload (8..size)]`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnumLayout {
    pub size: u32,
    pub align: u32,
    pub variants: Vec<VariantLayout>,
}

/// Layout unificado compartido por JIT y AOT (alineación uniforme a 8 bytes).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeLayout {
    Scalar { size: u32, align: u32 },
    Fat { size: u32, align: u32 },
    Struct(StructLayout),
    Enum(EnumLayout),
}

impl TypeLayout {
    /// Tamaño en bytes dentro de agregados o stack slots (`% 8 == 0`).
    pub fn size(&self) -> u32 {
        match self {
            Self::Scalar { size, .. } | Self::Fat { size, .. } => *size,
            Self::Struct(s) => s.size,
            Self::Enum(e) => e.size,
        }
    }

    /// Alineación en bytes (siempre `8`).
    pub fn align(&self) -> u32 {
        match self {
            Self::Scalar { align, .. } | Self::Fat { align, .. } => *align,
            Self::Struct(s) => s.align,
            Self::Enum(e) => e.align,
        }
    }
}

/// Calcula el `TypeLayout` uniforme (alineación 8 bytes) de un `IrTy`.
pub fn compute_type_layout(ty: &IrTy, hir: &HirModule) -> Result<TypeLayout, CraneliftError> {
    let mut visiting = BTreeSet::new();
    compute_type_layout_inner(ty, hir, &mut visiting)
}

/// Calcula el `StructLayout` de un `struct` o `type ... = struct`.
pub fn compute_struct_layout(
    struct_id: &NodeId,
    hir: &HirModule,
) -> Result<StructLayout, CraneliftError> {
    let mut visiting = BTreeSet::new();
    compute_struct_layout_inner(struct_id, hir, &mut visiting)
}

/// Calcula el `EnumLayout` de un `enum`.
pub fn compute_enum_layout(
    enum_id: &NodeId,
    hir: &HirModule,
) -> Result<EnumLayout, CraneliftError> {
    let mut visiting = BTreeSet::new();
    compute_enum_layout_inner(enum_id, hir, &mut visiting)
}

/// Calcula el `EnumLayout` de `Option<T>`.
pub(crate) fn compute_option_layout(
    inner: &IrTy,
    hir: &HirModule,
) -> Result<EnumLayout, CraneliftError> {
    let mut visiting = BTreeSet::new();
    compute_option_layout_inner(inner, hir, &mut visiting)
}

/// Calcula el `EnumLayout` de `Result<T, E>`.
pub(crate) fn compute_result_layout(
    ok: &IrTy,
    err: &IrTy,
    hir: &HirModule,
) -> Result<EnumLayout, CraneliftError> {
    let mut visiting = BTreeSet::new();
    compute_result_layout_inner(ok, err, hir, &mut visiting)
}

/// Stride de elemento en bytes dentro de un slice `[elem_ty]`.
pub fn slice_elem_stride(
    elem_ty: &IrTy,
    hir: &HirModule,
    pointer_type: Type,
) -> Result<u32, CraneliftError> {
    match elem_ty {
        IrTy::Scalar(s) => Ok(s.clif_type(pointer_type).bytes()),
        IrTy::Arena => Ok(pointer_type.bytes()),
        IrTy::Str | IrTy::Slice(_) => Ok(16),
        IrTy::Struct(_) | IrTy::Enum(_) | IrTy::Option(_) | IrTy::Result(_, _) => {
            let layout = compute_type_layout(elem_ty, hir)?;
            Ok(layout.size().max(8))
        }
    }
}

fn compute_type_layout_inner(
    ty: &IrTy,
    hir: &HirModule,
    visiting: &mut BTreeSet<NodeId>,
) -> Result<TypeLayout, CraneliftError> {
    match ty {
        IrTy::Scalar(_) | IrTy::Arena => Ok(TypeLayout::Scalar { size: 8, align: 8 }),
        IrTy::Str | IrTy::Slice(_) => Ok(TypeLayout::Fat { size: 16, align: 8 }),
        IrTy::Struct(id) => Ok(TypeLayout::Struct(compute_struct_layout_inner(
            id, hir, visiting,
        )?)),
        IrTy::Enum(id) => Ok(TypeLayout::Enum(compute_enum_layout_inner(
            id, hir, visiting,
        )?)),
        IrTy::Option(inner) => Ok(TypeLayout::Enum(compute_option_layout_inner(
            inner, hir, visiting,
        )?)),
        IrTy::Result(ok, err) => Ok(TypeLayout::Enum(compute_result_layout_inner(
            ok, err, hir, visiting,
        )?)),
    }
}

fn compute_option_layout_inner(
    inner: &IrTy,
    hir: &HirModule,
    visiting: &mut BTreeSet<NodeId>,
) -> Result<EnumLayout, CraneliftError> {
    let inner_size = compute_type_layout_inner(inner, hir, visiting)?.size();
    let payload_size = align_up_8(inner_size)?;
    let total_size = 8u32.checked_add(payload_size).ok_or_else(|| {
        CraneliftError::Codegen("desbordamiento de tamaño en Option<T>".to_string())
    })?;
    Ok(EnumLayout {
        size: total_size,
        align: 8,
        variants: vec![
            VariantLayout {
                name: "None".to_string(),
                tag: 0,
                fields: Vec::new(),
            },
            VariantLayout {
                name: "Some".to_string(),
                tag: 1,
                fields: vec![(0, inner.clone())],
            },
        ],
    })
}

fn compute_result_layout_inner(
    ok: &IrTy,
    err: &IrTy,
    hir: &HirModule,
    visiting: &mut BTreeSet<NodeId>,
) -> Result<EnumLayout, CraneliftError> {
    let ok_size = align_up_8(compute_type_layout_inner(ok, hir, visiting)?.size())?;
    let err_size = align_up_8(compute_type_layout_inner(err, hir, visiting)?.size())?;
    let max_payload = ok_size.max(err_size);
    let total_size = 8u32.checked_add(max_payload).ok_or_else(|| {
        CraneliftError::Codegen("desbordamiento de tamaño en Result<T, E>".to_string())
    })?;
    Ok(EnumLayout {
        size: total_size,
        align: 8,
        variants: vec![
            VariantLayout {
                name: "Ok".to_string(),
                tag: 0,
                fields: vec![(0, ok.clone())],
            },
            VariantLayout {
                name: "Err".to_string(),
                tag: 1,
                fields: vec![(0, err.clone())],
            },
        ],
    })
}

fn align_up_8(n: u32) -> Result<u32, CraneliftError> {
    n.checked_add(7)
        .map(|v| v & !7)
        .ok_or_else(|| CraneliftError::Codegen("desbordamiento de tamaño de tipo".to_string()))
}

fn compute_struct_layout_inner(
    struct_id: &NodeId,
    hir: &HirModule,
    visiting: &mut BTreeSet<NodeId>,
) -> Result<StructLayout, CraneliftError> {
    if !visiting.insert(struct_id.clone()) {
        return Err(CraneliftError::Type(format!(
            "ciclo de tipos recursivo de tamaño infinito en struct '{struct_id}'"
        )));
    }

    let res = (|| {
        let (mod_opt, fields) = struct_fields_of(struct_id, hir).ok_or_else(|| {
            CraneliftError::Type(format!("tipo struct desconocido '{struct_id}'"))
        })?;
        let mut offset = 0u32;
        let mut layout_fields = Vec::with_capacity(fields.len());
        for f in fields {
            let fty = resolve_type_expr(&f.ty, hir, mod_opt)?;
            let fsize = compute_type_layout_inner(&fty, hir, visiting)?.size();
            offset = align_up_8(offset)?;
            layout_fields.push(FieldLayout {
                name: f.name.clone(),
                offset,
                ty: fty,
            });
            offset = offset.checked_add(fsize).ok_or_else(|| {
                CraneliftError::Codegen(format!("desbordamiento de tamaño en struct '{struct_id}'"))
            })?;
        }
        let size = align_up_8(offset)?;
        Ok(StructLayout {
            size,
            align: 8,
            fields: layout_fields,
        })
    })();

    visiting.remove(struct_id);
    res
}

fn compute_enum_layout_inner(
    enum_id: &NodeId,
    hir: &HirModule,
    visiting: &mut BTreeSet<NodeId>,
) -> Result<EnumLayout, CraneliftError> {
    if !visiting.insert(enum_id.clone()) {
        return Err(CraneliftError::Type(format!(
            "ciclo de tipos recursivo de tamaño infinito en enum '{enum_id}'"
        )));
    }

    let res = (|| {
        let (mod_opt, variants) = enum_variants_of(enum_id, hir)
            .ok_or_else(|| CraneliftError::Type(format!("tipo enum desconocido '{enum_id}'")))?;
        let mut max_payload = 0u32;
        let mut layout_variants = Vec::with_capacity(variants.len());
        for (idx, v) in variants.iter().enumerate() {
            let mut p_offset = 0u32;
            let mut v_fields = Vec::with_capacity(v.fields.len());
            for fty_expr in &v.fields {
                let fty = resolve_type_expr(fty_expr, hir, mod_opt)?;
                let fsize = compute_type_layout_inner(&fty, hir, visiting)?.size();
                p_offset = align_up_8(p_offset)?;
                v_fields.push((p_offset, fty));
                p_offset = p_offset.checked_add(fsize).ok_or_else(|| {
                    CraneliftError::Codegen(format!("desbordamiento de tamaño en enum '{enum_id}'"))
                })?;
            }
            p_offset = align_up_8(p_offset)?;
            max_payload = max_payload.max(p_offset);
            layout_variants.push(VariantLayout {
                name: v.name.clone(),
                tag: idx as i64,
                fields: v_fields,
            });
        }
        let total_size = 8u32.checked_add(max_payload).ok_or_else(|| {
            CraneliftError::Codegen(format!("desbordamiento de tamaño en enum '{enum_id}'"))
        })?;
        Ok(EnumLayout {
            size: total_size,
            align: 8,
            variants: layout_variants,
        })
    })();

    visiting.remove(enum_id);
    res
}

/// Obtiene los campos y el módulo de definición de un `struct` o `type ... = struct`.
pub fn struct_fields_of<'a>(
    struct_id: &NodeId,
    hir: &'a HirModule,
) -> Option<(Option<&'a str>, &'a [Field])> {
    let node = hir.get(struct_id)?;
    let mod_opt = node.hot_module.as_deref();
    match &node.kind {
        HirNodeKind::Struct(s) => Some((mod_opt, &s.fields)),
        HirNodeKind::Type(t) => match &t.base_type {
            BaseType::Struct(fields) => Some((mod_opt, fields)),
            BaseType::Named(_) => None,
        },
        _ => None,
    }
}

/// Obtiene las variantes y el módulo de definición de un `enum`.
pub fn enum_variants_of<'a>(
    enum_id: &NodeId,
    hir: &'a HirModule,
) -> Option<(Option<&'a str>, &'a [EnumVariant])> {
    let node = hir.get(enum_id)?;
    match &node.kind {
        HirNodeKind::Enum(e) => Some((node.hot_module.as_deref(), &e.variants)),
        _ => None,
    }
}

/// Resuelve una ruta de `struct` (p.ej. `Point` o `mod::Point`), siguiendo alias nominales.
pub fn resolve_struct_path(
    hir: &HirModule,
    caller_mod: Option<&str>,
    path: &[String],
) -> Result<NodeId, CraneliftError> {
    if path.is_empty() {
        return Err(CraneliftError::Type("ruta de struct vacía".to_string()));
    }
    let name = if path.len() == 1 {
        path[0].clone()
    } else {
        path.join("::")
    };
    let ty = resolve_type_name(&name, hir, caller_mod, 0)?;
    match ty {
        IrTy::Struct(id) => Ok(id),
        other => Err(CraneliftError::Type(format!(
            "'{}' no es un struct (es '{}')",
            path.join("::"),
            other.name()
        ))),
    }
}

/// Resuelve una ruta de `enum` (p.ej. `Event` o `mod::Event`), siguiendo alias nominales.
pub fn resolve_enum_path(
    hir: &HirModule,
    caller_mod: Option<&str>,
    enum_path: &[String],
) -> Result<NodeId, CraneliftError> {
    if enum_path.is_empty() {
        return Err(CraneliftError::Type("ruta de enum vacía".to_string()));
    }
    let name = if enum_path.len() == 1 {
        enum_path[0].clone()
    } else {
        enum_path.join("::")
    };
    let ty = resolve_type_name(&name, hir, caller_mod, 0)?;
    match ty {
        IrTy::Enum(id) => Ok(id),
        other => Err(CraneliftError::Type(format!(
            "'{}' no es un enum (es '{}')",
            enum_path.join("::"),
            other.name()
        ))),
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
        return Ok(IrTy::Slice(Box::new(resolved_elem)));
    }

    if ty.name == "str" {
        if !ty.type_args.is_empty() {
            return Err(CraneliftError::Type(
                "el tipo 'str' no acepta argumentos de tipo genéricos".to_string(),
            ));
        }
        if ty.access == Some(AccessMode::Write) {
            return Err(CraneliftError::Type(
                "el tipo 'str' es inmutable y no admite acceso 'write'".to_string(),
            ));
        }
        return Ok(IrTy::Str);
    }

    if ty.name == "Option" {
        if ty.type_args.len() != 1 {
            return Err(CraneliftError::Type(format!(
                "'Option' requiere exactamente 1 argumento de tipo, encontrados {}",
                ty.type_args.len()
            )));
        }
        let inner = resolve_type_expr(&ty.type_args[0], hir, caller_mod)?;
        return Ok(IrTy::Option(Box::new(inner)));
    }

    if ty.name == "Result" {
        if ty.type_args.len() != 2 {
            return Err(CraneliftError::Type(format!(
                "'Result' requiere exactamente 2 argumentos de tipo, encontrados {}",
                ty.type_args.len()
            )));
        }
        let ok = resolve_type_expr(&ty.type_args[0], hir, caller_mod)?;
        let err = resolve_type_expr(&ty.type_args[1], hir, caller_mod)?;
        return Ok(IrTy::Result(Box::new(ok), Box::new(err)));
    }

    if !ty.type_args.is_empty() {
        return Err(CraneliftError::Type(format!(
            "el tipo '{}' no acepta argumentos de tipo genéricos",
            ty.name
        )));
    }

    let resolved = resolve_type_name(&ty.name, hir, caller_mod, 0)?;
    if ty.access.is_some() && matches!(resolved, IrTy::Scalar(_)) {
        return Err(CraneliftError::Unsupported(
            "parámetros read/write sobre tipos escalares aún no soportados en backend Cranelift"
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

    if name == "Arena" {
        return Ok(IrTy::Arena);
    }

    if let Some(scalar) = ScalarTy::from_builtin_name(name) {
        return Ok(IrTy::Scalar(scalar));
    }

    if let Some(inner) = name.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
        let resolved_elem = resolve_type_name(inner.trim(), hir, caller_mod, depth + 1)?;
        return Ok(IrTy::Slice(Box::new(resolved_elem)));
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
            match &node.kind {
                HirNodeKind::Struct(_) => return Ok(IrTy::Struct(id)),
                HirNodeKind::Enum(_) => return Ok(IrTy::Enum(id)),
                HirNodeKind::Type(decl) => {
                    return match &decl.base_type {
                        BaseType::Named(base) => {
                            resolve_type_name(base, hir, node.hot_module.as_deref(), depth + 1)
                        }
                        BaseType::Struct(_) => Ok(IrTy::Struct(id)),
                    };
                }
                _ => {}
            }
        }
    }

    Err(CraneliftError::Unsupported(format!(
        "tipo '{name}' aún no soportado en backend Cranelift"
    )))
}
