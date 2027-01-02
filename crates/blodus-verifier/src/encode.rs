//! Codificación de tipos, expresiones y llamadas HIR a términos lógicos (`Term`).

use std::collections::BTreeMap;

use blodus_ast::{
    BaseType, BinaryOp, ContractKind, PatternBindingKind, PatternKind, QuantifierKind, Span,
    TypeExpr, UnaryOp,
};
use blodus_hir::{
    lower_expr, resolve_callee, HirBlock, HirExpr, HirExprKind, HirFunction, HirMatchArmBody,
    HirModule, HirNode, HirNodeKind, HirStmtKind, NodeId,
};

use crate::rational::Rational;
use crate::term::{ArithOp, CmpOp, Sort, Term};

const MAX_TYPE_DEPTH: usize = 16;

/// Error producido cuando un fragmento del HIR aún no está soportado por el verificador.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EncodeError {
    pub message: String,
}

impl EncodeError {
    pub fn unsupported(msg: impl Into<String>) -> Self {
        Self {
            message: msg.into(),
        }
    }
}

/// Tabla compartida de constantes `enum` unitarios (p.ej. `Accion::Aislar -> 0`).
#[derive(Clone, Debug, Default)]
pub struct EnumTable {
    to_id: BTreeMap<String, i128>,
    from_id: BTreeMap<(String, i128), String>,
}

impl EnumTable {
    pub fn register(&mut self, full_path: &str) -> i128 {
        if let Some(&id) = self.to_id.get(full_path) {
            return id;
        }
        let id = self.to_id.len() as i128;
        self.to_id.insert(full_path.to_string(), id);
        if let Some((ty, _)) = full_path.rsplit_once("::") {
            self.from_id
                .insert((ty.to_string(), id), full_path.to_string());
        }
        id
    }

    pub fn lookup_id(&self, full_path: &str) -> Option<i128> {
        self.to_id.get(full_path).copied()
    }

    pub fn name_of(&self, type_name: &str, id: i128) -> Option<&str> {
        self.from_id
            .get(&(type_name.to_string(), id))
            .map(String::as_str)
    }

    pub fn ids_for_type(&self, type_name: &str) -> Vec<i128> {
        let prefix = format!("{type_name}::");
        self.to_id
            .iter()
            .filter_map(|(k, &v)| k.starts_with(&prefix).then_some(v))
            .collect()
    }
}

/// Pre-registra todas las variantes de enums unitarios declarados (`HirNodeKind::Enum`)
/// para garantizar dominio cerrado incluso si alguna variante no aparece en la función/contrato.
pub fn preregister_unit_enums(module: &HirModule, enums: &mut EnumTable) {
    for id in &module.order {
        let Some(node) = module.get(id) else {
            continue;
        };
        if let HirNodeKind::Enum(e) = &node.kind {
            if e.variants.iter().all(|v| v.fields.is_empty()) {
                for v in &e.variants {
                    enums.register(&format!("{}::{}", e.name, v.name));
                }
            }
        }
    }
}

/// Campo ya resuelto de un `struct`.
#[derive(Clone, Debug)]
pub struct ResolvedField {
    pub name: String,
    pub ty: ResolvedType,
}

/// Variante ya resuelta de un `enum` con payloads.
#[derive(Clone, Debug)]
pub struct ResolvedVariant {
    pub name: String,
    pub fields: Vec<ResolvedType>,
}

/// Hoja escalar aplanada de un `ResolvedType`.
#[derive(Clone, Debug)]
pub struct LeafVar {
    /// Sufijo separado por `.` ("" para escalar/array, "x", "header.id", "tag", "ok.x", "v1.0").
    pub suffix: String,
    pub sort: Sort,
    pub bounds: Option<(Option<i128>, Option<i128>)>,
    pub refinements: Vec<HirExpr>,
    /// Si esta hoja es un discriminante `.tag`, número de variantes `N` (`0 <= tag < N`).
    pub tag_count: Option<usize>,
}

/// Tipo Blodus resuelto a sort lógico, cotas implícitas y refinamientos.
#[derive(Clone, Debug)]
pub enum ResolvedType {
    Scalar {
        sort: Sort,
        bounds: Option<(Option<i128>, Option<i128>)>,
        /// Expresiones HIR de refinamiento (usan `self`).
        refinements: Vec<HirExpr>,
    },
    Array {
        elem_sort: Sort,
        elem_bounds: Option<(Option<i128>, Option<i128>)>,
        elem_refinements: Vec<HirExpr>,
    },
    Struct {
        name: String,
        fields: Vec<ResolvedField>,
    },
    Enum {
        name: String,
        variants: Vec<ResolvedVariant>,
    },
    Option(Box<ResolvedType>),
    Result(Box<ResolvedType>, Box<ResolvedType>),
    /// Placeholder parcial durante inferencia de tipos locales (`None`, `Ok(v)`, `Err(e)`).
    Unknown,
}

/// Une un prefijo y un sufijo de hoja con `.` cuando ambos son no vacíos.
pub fn join_leaf(prefix: &str, suffix: &str) -> String {
    if prefix.is_empty() {
        suffix.to_string()
    } else if suffix.is_empty() {
        prefix.to_string()
    } else {
        format!("{prefix}.{suffix}")
    }
}

impl ResolvedType {
    pub fn is_composite(&self) -> bool {
        matches!(
            self,
            Self::Struct { .. } | Self::Enum { .. } | Self::Option(_) | Self::Result(_, _)
        )
    }

    pub fn scalar_sort(&self) -> Option<&Sort> {
        match self {
            Self::Scalar { sort, .. } => Some(sort),
            _ => None,
        }
    }

    pub fn to_sort(&self) -> Option<Sort> {
        match self {
            Self::Scalar { sort, .. } => Some(sort.clone()),
            Self::Array { elem_sort, .. } => Some(Sort::Array(Box::new(elem_sort.clone()))),
            Self::Struct { .. } | Self::Enum { .. } | Self::Option(_) | Self::Result(_, _) => None,
            Self::Unknown => Some(Sort::Int),
        }
    }

    /// Aplana el tipo en hojas escalares deterministas.
    pub fn leaves(&self) -> Vec<LeafVar> {
        let mut out = Vec::new();
        self.collect_leaves("", &mut out);
        out
    }

    fn collect_leaves(&self, prefix: &str, out: &mut Vec<LeafVar>) {
        match self {
            Self::Scalar {
                sort,
                bounds,
                refinements,
            } => {
                out.push(LeafVar {
                    suffix: prefix.to_string(),
                    sort: sort.clone(),
                    bounds: *bounds,
                    refinements: refinements.clone(),
                    tag_count: None,
                });
            }
            Self::Array { elem_sort, .. } => {
                out.push(LeafVar {
                    suffix: prefix.to_string(),
                    sort: Sort::Array(Box::new(elem_sort.clone())),
                    bounds: None,
                    refinements: Vec::new(),
                    tag_count: None,
                });
            }
            Self::Struct { fields, .. } => {
                for f in fields {
                    let sub = join_leaf(prefix, &f.name);
                    f.ty.collect_leaves(&sub, out);
                }
            }
            Self::Option(inner) => {
                out.push(LeafVar {
                    suffix: join_leaf(prefix, "tag"),
                    sort: Sort::Int,
                    bounds: Some((Some(0), Some(1))),
                    refinements: Vec::new(),
                    tag_count: Some(2),
                });
                let sub = join_leaf(prefix, "some");
                inner.collect_leaves(&sub, out);
            }
            Self::Result(ok, err) => {
                out.push(LeafVar {
                    suffix: join_leaf(prefix, "tag"),
                    sort: Sort::Int,
                    bounds: Some((Some(0), Some(1))),
                    refinements: Vec::new(),
                    tag_count: Some(2),
                });
                let sub_ok = join_leaf(prefix, "ok");
                ok.collect_leaves(&sub_ok, out);
                let sub_err = join_leaf(prefix, "err");
                err.collect_leaves(&sub_err, out);
            }
            Self::Enum { variants, .. } => {
                out.push(LeafVar {
                    suffix: join_leaf(prefix, "tag"),
                    sort: Sort::Int,
                    bounds: Some((Some(0), Some(variants.len().saturating_sub(1) as i128))),
                    refinements: Vec::new(),
                    tag_count: Some(variants.len()),
                });
                for (vi, var) in variants.iter().enumerate() {
                    for (fi, fty) in var.fields.iter().enumerate() {
                        let sub = join_leaf(prefix, &format!("v{vi}.{fi}"));
                        fty.collect_leaves(&sub, out);
                    }
                }
            }
            Self::Unknown => {
                out.push(LeafVar {
                    suffix: prefix.to_string(),
                    sort: Sort::Int,
                    bounds: None,
                    refinements: Vec::new(),
                    tag_count: None,
                });
            }
        }
    }

    pub fn contains_unknown(&self) -> bool {
        match self {
            Self::Unknown => true,
            Self::Option(inner) => inner.contains_unknown(),
            Self::Result(ok, err) => ok.contains_unknown() || err.contains_unknown(),
            Self::Struct { fields, .. } => fields.iter().any(|f| f.ty.contains_unknown()),
            Self::Enum { variants, .. } => variants
                .iter()
                .any(|v| v.fields.iter().any(Self::contains_unknown)),
            Self::Scalar { .. } | Self::Array { .. } => false,
        }
    }

    pub fn resolve_unknowns_to_int(&self) -> ResolvedType {
        match self {
            Self::Unknown => int_type(None, None),
            Self::Option(inner) => Self::Option(Box::new(inner.resolve_unknowns_to_int())),
            Self::Result(ok, err) => Self::Result(
                Box::new(ok.resolve_unknowns_to_int()),
                Box::new(err.resolve_unknowns_to_int()),
            ),
            Self::Struct { name, fields } => Self::Struct {
                name: name.clone(),
                fields: fields
                    .iter()
                    .map(|f| ResolvedField {
                        name: f.name.clone(),
                        ty: f.ty.resolve_unknowns_to_int(),
                    })
                    .collect(),
            },
            Self::Enum { name, variants } => Self::Enum {
                name: name.clone(),
                variants: variants
                    .iter()
                    .map(|v| ResolvedVariant {
                        name: v.name.clone(),
                        fields: v.fields.iter().map(Self::resolve_unknowns_to_int).collect(),
                    })
                    .collect(),
            },
            other => other.clone(),
        }
    }
}

/// Unifica dos `ResolvedType` (útil para brazos `match` o inferencia de `Option`/`Result`).
pub fn unify_resolved_types(a: &ResolvedType, b: &ResolvedType) -> Option<ResolvedType> {
    match (a, b) {
        (ResolvedType::Unknown, other) | (other, ResolvedType::Unknown) => Some(other.clone()),
        (ResolvedType::Option(ia), ResolvedType::Option(ib)) => Some(ResolvedType::Option(
            Box::new(unify_resolved_types(ia, ib)?),
        )),
        (ResolvedType::Result(oa, ea), ResolvedType::Result(ob, eb)) => Some(ResolvedType::Result(
            Box::new(unify_resolved_types(oa, ob)?),
            Box::new(unify_resolved_types(ea, eb)?),
        )),
        (
            ResolvedType::Scalar {
                sort: Sort::Real, ..
            },
            ResolvedType::Scalar {
                sort: Sort::Int, ..
            },
        )
        | (
            ResolvedType::Scalar {
                sort: Sort::Int, ..
            },
            ResolvedType::Scalar {
                sort: Sort::Real, ..
            },
        ) => Some(ResolvedType::Scalar {
            sort: Sort::Real,
            bounds: None,
            refinements: Vec::new(),
        }),
        (ResolvedType::Scalar { sort: sa, .. }, ResolvedType::Scalar { sort: sb, .. })
            if sa == sb =>
        {
            Some(a.clone())
        }
        (ResolvedType::Struct { name: na, .. }, ResolvedType::Struct { name: nb, .. })
            if na == nb =>
        {
            Some(a.clone())
        }
        (ResolvedType::Enum { name: na, .. }, ResolvedType::Enum { name: nb, .. }) if na == nb => {
            Some(a.clone())
        }
        (ResolvedType::Array { elem_sort: ea, .. }, ResolvedType::Array { elem_sort: eb, .. })
            if ea == eb =>
        {
            Some(a.clone())
        }
        _ => None,
    }
}

/// Valor codificado (escalar o compuesto aplanado por sufijo relativo).
#[derive(Clone, Debug)]
pub enum EncodedValue {
    Scalar(Term),
    Composite {
        ty: Option<ResolvedType>,
        leaves: BTreeMap<String, Term>,
    },
}

impl EncodedValue {
    pub fn into_scalar(self) -> Result<Term, EncodeError> {
        match self {
            Self::Scalar(t) => Ok(t),
            Self::Composite { .. } => Err(EncodeError::unsupported(
                "Se esperaba un valor escalar pero se encontró un tipo compuesto",
            )),
        }
    }

    pub fn from_var_and_type(base: &str, rt: &ResolvedType) -> Self {
        if rt.is_composite() {
            let mut leaves = BTreeMap::new();
            for leaf in rt.leaves() {
                let full = join_leaf(base, &leaf.suffix);
                leaves.insert(leaf.suffix, Term::Var(full));
            }
            Self::Composite {
                ty: Some(rt.clone()),
                leaves,
            }
        } else {
            Self::Scalar(Term::Var(base.to_string()))
        }
    }
}

pub fn default_term_for_sort(sort: &Sort) -> Term {
    match sort {
        Sort::Bool => Term::Bool(false),
        Sort::Real => Term::Real(Rational::zero()),
        Sort::Int | Sort::Enum(_) | Sort::Array(_) => Term::Int(0),
    }
}

/// Materializa un `EncodedValue` al mapa completo de sufijos relativos esperado por `rt`.
pub fn materialize_leaves(
    val: &EncodedValue,
    rt: &ResolvedType,
) -> Result<BTreeMap<String, Term>, EncodeError> {
    if !rt.is_composite() {
        let mut out = BTreeMap::new();
        match val {
            EncodedValue::Scalar(t) => {
                out.insert(String::new(), t.clone());
                return Ok(out);
            }
            EncodedValue::Composite { .. } => {
                return Err(EncodeError::unsupported(
                    "Se esperaba un valor escalar para el tipo destino",
                ));
            }
        }
    }

    let EncodedValue::Composite { leaves, .. } = val else {
        return Err(EncodeError::unsupported(
            "Se esperaba un valor compuesto (struct/enum/Option/Result)",
        ));
    };

    let mut out = BTreeMap::new();
    for leaf in rt.leaves() {
        let term = leaves
            .get(&leaf.suffix)
            .cloned()
            .unwrap_or_else(|| default_term_for_sort(&leaf.sort));
        out.insert(leaf.suffix, term);
    }
    Ok(out)
}

/// Sitio de acceso a array (`arr[idx]`) con su guarda sensible al camino.
#[derive(Clone, Debug)]
pub struct BoundsSite {
    pub index: usize,
    pub idx: Term,
    pub len: Term,
    pub guard: Term,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct PendingBoundsSite {
    pub index: usize,
    pub idx: Term,
    pub len: Term,
    pub guards: Vec<Term>,
    pub span: Span,
}

impl PendingBoundsSite {
    pub fn into_bounds_site(self) -> BoundsSite {
        BoundsSite {
            index: self.index,
            idx: self.idx,
            len: self.len,
            guard: Term::and_all(self.guards),
            span: self.span,
        }
    }

    pub fn substitute_many(&mut self, map: &BTreeMap<String, Term>) {
        self.idx = self.idx.substitute_many(map);
        self.len = self.len.substitute_many(map);
        for g in &mut self.guards {
            *g = g.substitute_many(map);
        }
    }
}

/// Registro de una llamada a función de usuario durante la codificación WP.
#[derive(Clone, Debug)]
pub struct CallSite {
    pub index: usize,
    pub var: String,
    pub pre: Term,
    pub post: Term,
    pub span: Span,
    pub callee: NodeId,
}

/// Registro de una hoja de tipo `Enum` unitario para añadir su dominio cerrado tras codificar.
#[derive(Clone, Debug)]
pub struct EnumVarRecord {
    pub var_name: String,
    pub enum_name: String,
    pub guard: Option<Term>,
}

/// Contexto mutable de codificación para una función.
pub struct EncodeCtx<'a> {
    pub module: &'a HirModule,
    pub caller_mod: Option<&'a str>,
    pub enums: &'a mut EnumTable,
    pub sorts: &'a mut BTreeMap<String, Sort>,
    /// Tipo resuelto de parámetros declarados.
    pub param_types: BTreeMap<String, ResolvedType>,
    /// Sorts de variables locales (hojas escalares) introducidas con `let`, `for` o patrones.
    pub local_sorts: BTreeMap<String, Sort>,
    /// Tipos resueltos de variables locales.
    pub local_types: BTreeMap<String, ResolvedType>,
    /// Tipo resuelto del retorno de la función actual (si existe).
    pub result_type: Option<ResolvedType>,
    /// Cotas de discriminantes `.tag` (`0 <= tag < N`) para preservar en `build_havoc`.
    pub tag_bounds: BTreeMap<String, usize>,
    /// Variables con sort `Sort::Enum(name)` que deben recibir restricción de dominio cerrado.
    pub enum_vars: Vec<EnumVarRecord>,
    pub allow_result: bool,
    pub self_var: Option<Term>,
    pub call_counter: usize,
    pub bounds_counter: usize,
    pub bounds_var_counter: usize,
    pub array_lit_counter: usize,
    pub array_lit_lens: BTreeMap<String, usize>,
    pub guards: Vec<Term>,
    pub recorded_bounds: Vec<PendingBoundsSite>,
}

impl<'a> EncodeCtx<'a> {
    pub fn new(
        module: &'a HirModule,
        caller_mod: Option<&'a str>,
        enums: &'a mut EnumTable,
        sorts: &'a mut BTreeMap<String, Sort>,
    ) -> Self {
        Self {
            module,
            caller_mod,
            enums,
            sorts,
            param_types: BTreeMap::new(),
            local_sorts: BTreeMap::new(),
            local_types: BTreeMap::new(),
            result_type: None,
            tag_bounds: BTreeMap::new(),
            enum_vars: Vec::new(),
            allow_result: false,
            self_var: None,
            call_counter: 0,
            bounds_counter: 0,
            bounds_var_counter: 0,
            array_lit_counter: 0,
            array_lit_lens: BTreeMap::new(),
            guards: Vec::new(),
            recorded_bounds: Vec::new(),
        }
    }

    /// Determina el `Sort` de un identificador en ámbito.
    pub fn lookup_var_sort(&self, name: &str) -> Option<Sort> {
        if let Some(s) = self.sorts.get(name) {
            return Some(s.clone());
        }
        if let Some(s) = self.local_sorts.get(name) {
            return Some(s.clone());
        }
        if let Some(ty) = self.param_types.get(name) {
            return ty.to_sort();
        }
        None
    }

    pub fn lookup_var_resolved_type(&self, name: &str) -> Option<&ResolvedType> {
        self.local_types
            .get(name)
            .or_else(|| self.param_types.get(name))
    }

    pub fn reset_pass_counters(&mut self) {
        self.call_counter = 0;
        self.bounds_counter = 0;
        self.guards.clear();
        self.recorded_bounds.clear();
    }
}

/// Resuelve una `TypeExpr` (incluyendo slices `[T]`, `Option<T>`, `Result<T, E>`).
pub fn resolve_type_expr(
    module: &HirModule,
    caller_mod: Option<&str>,
    ty: &TypeExpr,
    depth: usize,
) -> Result<ResolvedType, EncodeError> {
    if depth > MAX_TYPE_DEPTH {
        return Err(EncodeError::unsupported(format!(
            "Recursión excesiva resolviendo el tipo '{}'",
            ty.name
        )));
    }
    if let Some(elem) = ty.slice_elem() {
        let resolved_elem = resolve_type_expr(module, caller_mod, elem, depth + 1)?;
        match resolved_elem {
            ResolvedType::Scalar {
                sort,
                bounds,
                mut refinements,
            } => {
                if let Some(r) = &elem.refinement {
                    refinements.push(lower_expr(r));
                }
                return Ok(ResolvedType::Array {
                    elem_sort: sort,
                    elem_bounds: bounds,
                    elem_refinements: refinements,
                });
            }
            _ => {
                return Err(EncodeError::unsupported(format!(
                    "Tipo de elemento '{}' en slice no soportado por el verificador",
                    elem.name
                )));
            }
        }
    }

    match ty.name.as_str() {
        "Option" => {
            if ty.type_args.len() != 1 {
                return Err(EncodeError::unsupported(
                    "'Option' requiere exactamente 1 argumento de tipo",
                ));
            }
            let inner = resolve_type_expr(module, caller_mod, &ty.type_args[0], depth + 1)?;
            if matches!(inner, ResolvedType::Array { .. }) {
                return Err(EncodeError::unsupported(
                    "Slice dentro de 'Option' aún no soportado por el verificador",
                ));
            }
            return Ok(ResolvedType::Option(Box::new(inner)));
        }
        "Result" => {
            if ty.type_args.len() != 2 {
                return Err(EncodeError::unsupported(
                    "'Result' requiere exactamente 2 argumentos de tipo",
                ));
            }
            let ok = resolve_type_expr(module, caller_mod, &ty.type_args[0], depth + 1)?;
            let err = resolve_type_expr(module, caller_mod, &ty.type_args[1], depth + 1)?;
            if matches!(ok, ResolvedType::Array { .. }) || matches!(err, ResolvedType::Array { .. })
            {
                return Err(EncodeError::unsupported(
                    "Slice dentro de 'Result' aún no soportado por el verificador",
                ));
            }
            return Ok(ResolvedType::Result(Box::new(ok), Box::new(err)));
        }
        _ => {}
    }

    resolve_type(module, caller_mod, &ty.name, depth)
}

/// Resuelve un nombre de tipo (`u8`, `f32`, `Porcentaje`, `Paquete`, `Accion`, etc.).
pub fn resolve_type(
    module: &HirModule,
    caller_mod: Option<&str>,
    name: &str,
    depth: usize,
) -> Result<ResolvedType, EncodeError> {
    if depth > MAX_TYPE_DEPTH {
        return Err(EncodeError::unsupported(format!(
            "Recursión excesiva resolviendo el tipo '{name}'"
        )));
    }

    match name {
        "i8" => return Ok(int_type(Some(i8::MIN as i128), Some(i8::MAX as i128))),
        "i16" => return Ok(int_type(Some(i16::MIN as i128), Some(i16::MAX as i128))),
        "i32" => return Ok(int_type(Some(i32::MIN as i128), Some(i32::MAX as i128))),
        "i64" | "isize" => return Ok(int_type(Some(i64::MIN as i128), Some(i64::MAX as i128))),
        "i128" => return Ok(int_type(None, None)),
        "u8" => return Ok(int_type(Some(0), Some(u8::MAX as i128))),
        "u16" => return Ok(int_type(Some(0), Some(u16::MAX as i128))),
        "u32" => return Ok(int_type(Some(0), Some(u32::MAX as i128))),
        "u64" | "usize" => return Ok(int_type(Some(0), Some(u64::MAX as i128))),
        "u128" => return Ok(int_type(Some(0), None)),
        "f32" | "f64" => {
            return Ok(ResolvedType::Scalar {
                sort: Sort::Real,
                bounds: None,
                refinements: Vec::new(),
            });
        }
        "bool" => {
            return Ok(ResolvedType::Scalar {
                sort: Sort::Bool,
                bounds: None,
                refinements: Vec::new(),
            });
        }
        "str" | "Arena" => {
            return Err(EncodeError::unsupported(format!(
                "Tipo '{name}' aún no soportado por el verificador"
            )));
        }
        _ => {}
    }

    if let Some(node) = lookup_type_node(module, caller_mod, name) {
        match &node.kind {
            HirNodeKind::Type(t) => match &t.base_type {
                BaseType::Named(base_name) => {
                    let mut base =
                        resolve_type(module, node.hot_module.as_deref(), base_name, depth + 1)?;
                    if let Some(ref_expr) = &t.refinement {
                        match &mut base {
                            ResolvedType::Scalar { refinements, .. } => {
                                refinements.push(ref_expr.clone());
                            }
                            _ => {
                                return Err(EncodeError::unsupported(format!(
                                    "Refinamiento directo sobre tipo compuesto '{name}' no soportado"
                                )));
                            }
                        }
                    }
                    return Ok(base);
                }
                BaseType::Struct(fields) => {
                    return resolve_struct_fields(
                        module,
                        node.hot_module.as_deref(),
                        name,
                        fields,
                        depth,
                    );
                }
            },
            HirNodeKind::Struct(s) => {
                return resolve_struct_fields(
                    module,
                    node.hot_module.as_deref(),
                    name,
                    &s.fields,
                    depth,
                );
            }
            HirNodeKind::Enum(e) => {
                if e.variants.iter().all(|v| v.fields.is_empty()) {
                    return Ok(ResolvedType::Scalar {
                        sort: Sort::Enum(name.to_string()),
                        bounds: None,
                        refinements: Vec::new(),
                    });
                }
                let mut resolved_variants = Vec::with_capacity(e.variants.len());
                for v in &e.variants {
                    let mut rfields = Vec::with_capacity(v.fields.len());
                    for fty in &v.fields {
                        let mut rf =
                            resolve_type_expr(module, node.hot_module.as_deref(), fty, depth + 1)?;
                        if matches!(rf, ResolvedType::Array { .. }) {
                            return Err(EncodeError::unsupported(format!(
                                "Slice en variante '{}::{}' no soportado por el verificador",
                                name, v.name
                            )));
                        }
                        if let Some(r) = &fty.refinement {
                            if let ResolvedType::Scalar { refinements, .. } = &mut rf {
                                refinements.push(lower_expr(r));
                            }
                        }
                        rfields.push(rf);
                    }
                    resolved_variants.push(ResolvedVariant {
                        name: v.name.clone(),
                        fields: rfields,
                    });
                }
                return Ok(ResolvedType::Enum {
                    name: name.to_string(),
                    variants: resolved_variants,
                });
            }
            HirNodeKind::Component(_) | HirNodeKind::Function(_) | HirNodeKind::System(_) => {}
        }
    }

    // Tipo no declarado ni primitivo: tratar como enum simbólico (p.ej. `Accion`).
    Ok(ResolvedType::Scalar {
        sort: Sort::Enum(name.to_string()),
        bounds: None,
        refinements: Vec::new(),
    })
}

fn resolve_struct_fields(
    module: &HirModule,
    caller_mod: Option<&str>,
    name: &str,
    fields: &[blodus_ast::Field],
    depth: usize,
) -> Result<ResolvedType, EncodeError> {
    let mut resolved_fields = Vec::with_capacity(fields.len());
    for field in fields {
        let mut fty = resolve_type_expr(module, caller_mod, &field.ty, depth + 1)?;
        if matches!(fty, ResolvedType::Array { .. }) {
            return Err(EncodeError::unsupported(format!(
                "Campo slice '{}' en struct '{name}' no soportado por el verificador",
                field.name
            )));
        }
        if let Some(r) = &field.ty.refinement {
            if let ResolvedType::Scalar { refinements, .. } = &mut fty {
                refinements.push(lower_expr(r));
            }
        }
        resolved_fields.push(ResolvedField {
            name: field.name.clone(),
            ty: fty,
        });
    }
    Ok(ResolvedType::Struct {
        name: name.to_string(),
        fields: resolved_fields,
    })
}

fn int_type(lo: Option<i128>, hi: Option<i128>) -> ResolvedType {
    ResolvedType::Scalar {
        sort: Sort::Int,
        bounds: if lo.is_some() || hi.is_some() {
            Some((lo, hi))
        } else {
            None
        },
        refinements: Vec::new(),
    }
}

pub fn lookup_type_node<'a>(
    module: &'a HirModule,
    caller_mod: Option<&str>,
    name: &str,
) -> Option<&'a HirNode> {
    if let Some(mod_name) = caller_mod {
        let qualified = NodeId::new(format!("{mod_name}::{name}"));
        if let Some(node) = module.get(&qualified) {
            if matches!(
                node.kind,
                HirNodeKind::Type(_) | HirNodeKind::Struct(_) | HirNodeKind::Enum(_)
            ) {
                return Some(node);
            }
        }
    }
    let top = NodeId::new(name);
    module.get(&top).filter(|n| {
        matches!(
            n.kind,
            HirNodeKind::Type(_) | HirNodeKind::Struct(_) | HirNodeKind::Enum(_)
        )
    })
}

pub fn resolve_struct_from_path(
    module: &HirModule,
    caller_mod: Option<&str>,
    path: &[String],
) -> Result<ResolvedType, EncodeError> {
    let (target_mod, name) = match path {
        [single] => (caller_mod, single.as_str()),
        [mod_name, item] => (Some(mod_name.as_str()), item.as_str()),
        _ => {
            return Err(EncodeError::unsupported(format!(
                "Ruta de struct '{}' no soportada",
                path.join("::")
            )));
        }
    };
    let rt = resolve_type(module, target_mod, name, 0)?;
    if matches!(rt, ResolvedType::Struct { .. }) {
        Ok(rt)
    } else {
        Err(EncodeError::unsupported(format!(
            "Tipo '{}' no es un struct conocido",
            path.join("::")
        )))
    }
}

pub fn resolve_enum_variant_info(
    module: &HirModule,
    caller_mod: Option<&str>,
    segs: &[String],
) -> Result<Option<(ResolvedType, usize)>, EncodeError> {
    if segs.len() < 2 {
        return Ok(None);
    }
    let enum_path = &segs[..segs.len() - 1];
    let variant_name = segs.last().unwrap();
    let (target_mod, enum_name) = match enum_path {
        [single] => (caller_mod, single.as_str()),
        [mod_name, item] => (Some(mod_name.as_str()), item.as_str()),
        _ => return Ok(None),
    };
    let Some(node) = lookup_type_node(module, target_mod, enum_name) else {
        return Ok(None);
    };
    let HirNodeKind::Enum(e) = &node.kind else {
        return Ok(None);
    };
    if e.variants.iter().all(|v| v.fields.is_empty()) {
        return Ok(None);
    }
    let Some(vi) = e.variants.iter().position(|v| &v.name == variant_name) else {
        return Err(EncodeError::unsupported(format!(
            "Variante desconocida '{}::{}'",
            enum_name, variant_name
        )));
    };
    let rt = resolve_type(module, node.hot_module.as_deref(), enum_name, 0)?;
    Ok(Some((rt, vi)))
}

/// Construye la conjunción de cotas implícitas para `var`.
pub fn bounds_term(var: &Term, bounds: Option<(Option<i128>, Option<i128>)>) -> Term {
    let Some((lo, hi)) = bounds else {
        return Term::Bool(true);
    };
    let mut parts = Vec::new();
    if let Some(l) = lo {
        parts.push(Term::cmp(CmpOp::Ge, var.clone(), Term::Int(l)));
    }
    if let Some(u) = hi {
        parts.push(Term::cmp(CmpOp::Le, var.clone(), Term::Int(u)));
    }
    Term::and_all(parts)
}

/// Registra todas las hojas de `rt` bajo `base` y genera sus restricciones de dominio/cotas/refinamientos.
pub fn register_and_constrain_type(
    base: &str,
    rt: &ResolvedType,
    ctx: &mut EncodeCtx<'_>,
    guard: Option<Term>,
    record_enum_var: bool,
) -> Result<Term, EncodeError> {
    let wrap_guard = |t: Term, g: &Option<Term>| -> Term {
        match g {
            Some(gv) => Term::implies(gv.clone(), t),
            None => t,
        }
    };

    match rt {
        ResolvedType::Scalar {
            sort,
            bounds,
            refinements,
        } => {
            ctx.sorts.insert(base.to_string(), sort.clone());
            if record_enum_var {
                if let Sort::Enum(ty_name) = sort {
                    ctx.enum_vars.push(EnumVarRecord {
                        var_name: base.to_string(),
                        enum_name: ty_name.clone(),
                        guard: guard.clone(),
                    });
                }
            }
            let v = Term::Var(base.to_string());
            let mut parts = vec![bounds_term(&v, *bounds)];
            for r in refinements {
                let prev = ctx.self_var.replace(v.clone());
                let encoded = encode_expr(r, ctx, false);
                ctx.self_var = prev;
                parts.push(encoded?.0);
            }
            Ok(wrap_guard(Term::and_all(parts), &guard))
        }
        ResolvedType::Array {
            elem_sort,
            elem_bounds,
            elem_refinements,
        } => {
            ctx.sorts
                .insert(base.to_string(), Sort::Array(Box::new(elem_sort.clone())));
            let v = Term::Var(base.to_string());
            let mut parts = vec![Term::and(
                Term::cmp(CmpOp::Ge, Term::ArrayLen(Box::new(v.clone())), Term::Int(0)),
                Term::cmp(
                    CmpOp::Le,
                    Term::ArrayLen(Box::new(v.clone())),
                    Term::Int(i64::MAX as i128),
                ),
            )];
            if elem_bounds.is_some() || !elem_refinements.is_empty() {
                let k_name = format!("__elem#{base}");
                let k_var = Term::Var(k_name.clone());
                let prev_sort = ctx.sorts.insert(k_name.clone(), Sort::Int);
                let sel = Term::Select(Box::new(v.clone()), Box::new(k_var));
                let mut body_parts = vec![bounds_term(&sel, *elem_bounds)];
                for r in elem_refinements {
                    let prev_self = ctx.self_var.replace(sel.clone());
                    let enc = encode_expr(r, ctx, false);
                    ctx.self_var = prev_self;
                    body_parts.push(enc?.0);
                }
                match prev_sort {
                    Some(s) => {
                        ctx.sorts.insert(k_name.clone(), s);
                    }
                    None => {
                        ctx.sorts.remove(&k_name);
                    }
                }
                parts.push(Term::Quantifier {
                    kind: QuantifierKind::ForAll,
                    var: k_name,
                    start: Box::new(Term::Int(0)),
                    end: Box::new(Term::ArrayLen(Box::new(v))),
                    body: Box::new(Term::and_all(body_parts)),
                });
            }
            Ok(wrap_guard(Term::and_all(parts), &guard))
        }
        ResolvedType::Struct { fields, .. } => {
            let mut parts = Vec::new();
            for field in fields {
                let sub = join_leaf(base, &field.name);
                parts.push(register_and_constrain_type(
                    &sub,
                    &field.ty,
                    ctx,
                    guard.clone(),
                    record_enum_var,
                )?);
            }
            Ok(Term::and_all(parts))
        }
        ResolvedType::Option(inner) => {
            let tag_name = join_leaf(base, "tag");
            ctx.sorts.insert(tag_name.clone(), Sort::Int);
            ctx.tag_bounds.insert(tag_name.clone(), 2);
            let tag_v = Term::Var(tag_name);
            let tag_dom = Term::and(
                Term::cmp(CmpOp::Ge, tag_v.clone(), Term::Int(0)),
                Term::cmp(CmpOp::Lt, tag_v.clone(), Term::Int(2)),
            );
            let g_some = Term::eq(tag_v, Term::Int(1));
            let inner_guard = match &guard {
                Some(g) => Some(Term::and(g.clone(), g_some)),
                None => Some(g_some),
            };
            let sub_some = join_leaf(base, "some");
            let inner_c =
                register_and_constrain_type(&sub_some, inner, ctx, inner_guard, record_enum_var)?;
            Ok(Term::and(wrap_guard(tag_dom, &guard), inner_c))
        }
        ResolvedType::Result(ok, err) => {
            let tag_name = join_leaf(base, "tag");
            ctx.sorts.insert(tag_name.clone(), Sort::Int);
            ctx.tag_bounds.insert(tag_name.clone(), 2);
            let tag_v = Term::Var(tag_name);
            let tag_dom = Term::and(
                Term::cmp(CmpOp::Ge, tag_v.clone(), Term::Int(0)),
                Term::cmp(CmpOp::Lt, tag_v.clone(), Term::Int(2)),
            );
            let g_ok = Term::eq(tag_v.clone(), Term::Int(0));
            let ok_guard = match &guard {
                Some(g) => Some(Term::and(g.clone(), g_ok)),
                None => Some(g_ok),
            };
            let g_err = Term::eq(tag_v, Term::Int(1));
            let err_guard = match &guard {
                Some(g) => Some(Term::and(g.clone(), g_err)),
                None => Some(g_err),
            };
            let ok_c = register_and_constrain_type(
                &join_leaf(base, "ok"),
                ok,
                ctx,
                ok_guard,
                record_enum_var,
            )?;
            let err_c = register_and_constrain_type(
                &join_leaf(base, "err"),
                err,
                ctx,
                err_guard,
                record_enum_var,
            )?;
            Ok(Term::and_all([wrap_guard(tag_dom, &guard), ok_c, err_c]))
        }
        ResolvedType::Enum { variants, .. } => {
            let tag_name = join_leaf(base, "tag");
            ctx.sorts.insert(tag_name.clone(), Sort::Int);
            ctx.tag_bounds.insert(tag_name.clone(), variants.len());
            let tag_v = Term::Var(tag_name);
            let tag_dom = Term::and(
                Term::cmp(CmpOp::Ge, tag_v.clone(), Term::Int(0)),
                Term::cmp(CmpOp::Lt, tag_v.clone(), Term::Int(variants.len() as i128)),
            );
            let mut parts = vec![wrap_guard(tag_dom, &guard)];
            for (vi, var) in variants.iter().enumerate() {
                let g_var = Term::eq(tag_v.clone(), Term::Int(vi as i128));
                let var_guard = match &guard {
                    Some(g) => Some(Term::and(g.clone(), g_var)),
                    None => Some(g_var),
                };
                for (fi, fty) in var.fields.iter().enumerate() {
                    let sub = join_leaf(base, &format!("v{vi}.{fi}"));
                    parts.push(register_and_constrain_type(
                        &sub,
                        fty,
                        ctx,
                        var_guard.clone(),
                        record_enum_var,
                    )?);
                }
            }
            Ok(Term::and_all(parts))
        }
        ResolvedType::Unknown => {
            ctx.sorts.insert(base.to_string(), Sort::Int);
            Ok(Term::Bool(true))
        }
    }
}

/// Registra un parámetro (escalar, array o compuesto) en `sorts` y `param_types`, y devuelve sus asunciones.
pub fn bind_param(name: &str, ty: &TypeExpr, ctx: &mut EncodeCtx<'_>) -> Result<Term, EncodeError> {
    let resolved = resolve_type_expr(ctx.module, ctx.caller_mod, ty, 0)?;
    let mut assumptions = Vec::new();
    assumptions.push(register_and_constrain_type(
        name, &resolved, ctx, None, true,
    )?);

    if let Some(param_ref) = &ty.refinement {
        let prev = ctx.self_var.replace(Term::Var(name.to_string()));
        let lowered = lower_expr(param_ref);
        let encoded = encode_expr(&lowered, ctx, false);
        ctx.self_var = prev;
        assumptions.push(encoded?.0);
    }

    ctx.param_types.insert(name.to_string(), resolved);
    Ok(Term::and_all(assumptions))
}

/// Registra las hojas de un tipo resuelto para una variable local (sin asumir refinamientos no demostrados).
pub fn register_local_resolved_type(
    base: &str,
    rt: &ResolvedType,
    ctx: &mut EncodeCtx<'_>,
) -> Result<(), EncodeError> {
    let resolved = rt.resolve_unknowns_to_int();
    ctx.local_types.insert(base.to_string(), resolved.clone());
    for leaf in resolved.leaves() {
        let full = join_leaf(base, &leaf.suffix);
        register_local_sort(&full, leaf.sort, ctx)?;
        if let Some(n) = leaf.tag_count {
            ctx.tag_bounds.insert(full, n);
        }
    }
    Ok(())
}

/// Recorre el cuerpo hacia adelante para registrar los `Sort` y `ResolvedType` de las variables locales.
pub fn collect_local_sorts(block: &HirBlock, ctx: &mut EncodeCtx<'_>) -> Result<(), EncodeError> {
    for (idx, stmt) in block.stmts.iter().enumerate() {
        match &stmt.kind {
            HirStmtKind::Let {
                name, ty, value, ..
            } => {
                if let Some(t) = ty {
                    if t.refinement.is_some() {
                        return Err(EncodeError::unsupported(format!(
                            "Refinamiento en variable local '{name}' no soportado"
                        )));
                    }
                    let rt = resolve_type_expr(ctx.module, ctx.caller_mod, t, 0)?;
                    register_local_resolved_type(name, &rt, ctx)?;
                } else {
                    let mut rt = infer_hir_expr_resolved_type(value, ctx)?;
                    if rt.contains_unknown() {
                        rt = refine_partial_local_type(name, rt, &block.stmts[idx + 1..], ctx)?;
                    }
                    register_local_resolved_type(name, &rt, ctx)?;
                }
                collect_expr_local_sorts(value, ctx)?;
            }
            HirStmtKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                collect_expr_local_sorts(condition, ctx)?;
                collect_local_sorts(then_branch, ctx)?;
                if let Some(els) = else_branch {
                    collect_local_sorts(els, ctx)?;
                }
            }
            HirStmtKind::While {
                condition,
                invariants,
                decreases,
                body,
            } => {
                collect_expr_local_sorts(condition, ctx)?;
                for inv in invariants {
                    collect_expr_local_sorts(inv, ctx)?;
                }
                if let Some(dec) = decreases {
                    collect_expr_local_sorts(dec, ctx)?;
                }
                collect_local_sorts(body, ctx)?;
            }
            HirStmtKind::For {
                binding,
                start,
                end,
                invariants,
                decreases,
                body,
            } => {
                collect_expr_local_sorts(start, ctx)?;
                collect_expr_local_sorts(end, ctx)?;
                for inv in invariants {
                    collect_expr_local_sorts(inv, ctx)?;
                }
                if let Some(dec) = decreases {
                    collect_expr_local_sorts(dec, ctx)?;
                }
                register_local_sort(binding, Sort::Int, ctx)?;
                collect_local_sorts(body, ctx)?;
            }
            HirStmtKind::ParallelFor { .. } => {
                return Err(EncodeError::unsupported(
                    "Sentencia 'parallel for' aún no soportada por el verificador WP".to_string(),
                ));
            }
            HirStmtKind::Arena { .. } => {
                return Err(EncodeError::unsupported(
                    "Bloque 'arena' aún no soportado por el verificador WP".to_string(),
                ));
            }
            HirStmtKind::Assign { target, value } => {
                collect_expr_local_sorts(target, ctx)?;
                collect_expr_local_sorts(value, ctx)?;
            }
            HirStmtKind::Return(Some(expr)) | HirStmtKind::Expr(expr) => {
                collect_expr_local_sorts(expr, ctx)?;
            }
            HirStmtKind::Return(None) => {}
        }
    }
    Ok(())
}

pub(crate) fn refine_partial_local_type(
    name: &str,
    mut rt: ResolvedType,
    rest: &[blodus_hir::HirStmt],
    ctx: &EncodeCtx<'_>,
) -> Result<ResolvedType, EncodeError> {
    let _ = refine_in_stmts(name, &mut rt, rest, ctx)?;
    Ok(rt)
}

fn refine_in_stmts(
    name: &str,
    rt: &mut ResolvedType,
    stmts: &[blodus_hir::HirStmt],
    ctx: &EncodeCtx<'_>,
) -> Result<bool, EncodeError> {
    for stmt in stmts {
        if !rt.contains_unknown() {
            return Ok(false);
        }
        match &stmt.kind {
            HirStmtKind::Let {
                name: let_name,
                value,
                ..
            } => {
                refine_in_expr(name, rt, value, ctx)?;
                if let_name == name {
                    return Ok(true);
                }
            }
            HirStmtKind::Assign { target, value } => {
                refine_in_expr(name, rt, value, ctx)?;
                if let HirExprKind::Ident(n) = &target.kind {
                    if n == name {
                        let rhs_rt = infer_hir_expr_resolved_type(value, ctx)?;
                        if let Some(u) = unify_resolved_types(rt, &rhs_rt) {
                            *rt = u;
                        }
                    }
                }
            }
            HirStmtKind::Return(Some(expr)) => {
                refine_in_expr(name, rt, expr, ctx)?;
                if let HirExprKind::Ident(n) = &expr.kind {
                    if n == name {
                        if let Some(ret_rt) = &ctx.result_type {
                            if let Some(u) = unify_resolved_types(rt, ret_rt) {
                                *rt = u;
                            }
                        }
                    }
                }
            }
            HirStmtKind::Expr(expr) => {
                refine_in_expr(name, rt, expr, ctx)?;
            }
            HirStmtKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                refine_in_expr(name, rt, condition, ctx)?;
                let _ = refine_in_stmts(name, rt, &then_branch.stmts, ctx)?;
                if let Some(els) = else_branch {
                    let _ = refine_in_stmts(name, rt, &els.stmts, ctx)?;
                }
            }
            HirStmtKind::While {
                condition, body, ..
            } => {
                refine_in_expr(name, rt, condition, ctx)?;
                let _ = refine_in_stmts(name, rt, &body.stmts, ctx)?;
            }
            HirStmtKind::For {
                binding,
                start,
                end,
                body,
                ..
            } => {
                refine_in_expr(name, rt, start, ctx)?;
                refine_in_expr(name, rt, end, ctx)?;
                if binding != name {
                    let _ = refine_in_stmts(name, rt, &body.stmts, ctx)?;
                }
            }
            HirStmtKind::Return(None)
            | HirStmtKind::ParallelFor { .. }
            | HirStmtKind::Arena { .. } => {}
        }
    }
    Ok(false)
}

fn refine_in_expr(
    name: &str,
    rt: &mut ResolvedType,
    expr: &HirExpr,
    ctx: &EncodeCtx<'_>,
) -> Result<(), EncodeError> {
    if !rt.contains_unknown() {
        return Ok(());
    }
    match &expr.kind {
        HirExprKind::Match { scrutinee, arms } => {
            refine_in_expr(name, rt, scrutinee, ctx)?;
            for arm in arms {
                let shadowed = matches!(
                    &arm.pattern.kind,
                    PatternKind::Variant { bindings, .. }
                        if bindings.iter().any(|b| matches!(&b.kind, PatternBindingKind::Ident(id) if id == name))
                );
                if shadowed {
                    continue;
                }
                match &arm.body {
                    HirMatchArmBody::Expr(e) => refine_in_expr(name, rt, e, ctx)?,
                    HirMatchArmBody::Block(b) => {
                        let _ = refine_in_stmts(name, rt, &b.stmts, ctx)?;
                    }
                }
            }
        }
        HirExprKind::Try { expr: inner }
        | HirExprKind::Unary { expr: inner, .. }
        | HirExprKind::FieldAccess { object: inner, .. } => {
            refine_in_expr(name, rt, inner, ctx)?;
        }
        HirExprKind::Binary { left, right, .. }
        | HirExprKind::Index {
            object: left,
            index: right,
        }
        | HirExprKind::Range {
            start: left,
            end: right,
        } => {
            refine_in_expr(name, rt, left, ctx)?;
            refine_in_expr(name, rt, right, ctx)?;
        }
        HirExprKind::Call { callee, args } => {
            refine_in_expr(name, rt, callee, ctx)?;
            for a in args {
                refine_in_expr(name, rt, a, ctx)?;
            }
        }
        HirExprKind::StructLit { fields, .. } => {
            for f in fields {
                refine_in_expr(name, rt, &f.value, ctx)?;
            }
        }
        HirExprKind::ArrayLit(elems) => {
            for e in elems {
                refine_in_expr(name, rt, e, ctx)?;
            }
        }
        HirExprKind::Quantifier { domain, body, .. } => {
            refine_in_expr(name, rt, domain, ctx)?;
            refine_in_expr(name, rt, body, ctx)?;
        }
        HirExprKind::IntLit(_)
        | HirExprKind::FloatLit(_)
        | HirExprKind::BoolLit(_)
        | HirExprKind::StringLit(_)
        | HirExprKind::Ident(_)
        | HirExprKind::Path(_) => {}
    }
    Ok(())
}

fn collect_expr_local_sorts(expr: &HirExpr, ctx: &mut EncodeCtx<'_>) -> Result<(), EncodeError> {
    match &expr.kind {
        HirExprKind::Match { scrutinee, arms } => {
            collect_expr_local_sorts(scrutinee, ctx)?;
            let scrut_rt = infer_hir_expr_resolved_type(scrutinee, ctx)?;
            for arm in arms {
                let mut saved_types = Vec::new();
                let mut saved_sorts = Vec::new();
                let mut saved_local_sorts = Vec::new();

                if let PatternKind::Variant { path, bindings } = &arm.pattern.kind {
                    let binding_types = pattern_binding_types(&scrut_rt, path);
                    for (b, bty) in bindings.iter().zip(binding_types) {
                        if let PatternBindingKind::Ident(b_name) = &b.kind {
                            let resolved_b = bty.resolve_unknowns_to_int();
                            saved_types.push((
                                b_name.clone(),
                                ctx.local_types.insert(b_name.clone(), resolved_b.clone()),
                            ));
                            for leaf in resolved_b.leaves() {
                                let full = join_leaf(b_name, &leaf.suffix);
                                saved_sorts.push((
                                    full.clone(),
                                    ctx.sorts.insert(full.clone(), leaf.sort.clone()),
                                ));
                                saved_local_sorts
                                    .push((full.clone(), ctx.local_sorts.insert(full, leaf.sort)));
                            }
                        }
                    }
                }

                let res = match &arm.body {
                    HirMatchArmBody::Expr(e) => collect_expr_local_sorts(e, ctx),
                    HirMatchArmBody::Block(b) => collect_local_sorts(b, ctx),
                };

                for (k, prev) in saved_local_sorts.into_iter().rev() {
                    match prev {
                        Some(s) => {
                            ctx.local_sorts.insert(k, s);
                        }
                        None => {
                            ctx.local_sorts.remove(&k);
                        }
                    }
                }
                for (k, prev) in saved_sorts.into_iter().rev() {
                    match prev {
                        Some(s) => {
                            ctx.sorts.insert(k, s);
                        }
                        None => {
                            ctx.sorts.remove(&k);
                        }
                    }
                }
                for (k, prev) in saved_types.into_iter().rev() {
                    match prev {
                        Some(t) => {
                            ctx.local_types.insert(k, t);
                        }
                        None => {
                            ctx.local_types.remove(&k);
                        }
                    }
                }
                res?;
            }
        }
        HirExprKind::Try { expr: inner }
        | HirExprKind::Unary { expr: inner, .. }
        | HirExprKind::FieldAccess { object: inner, .. } => {
            collect_expr_local_sorts(inner, ctx)?;
        }
        HirExprKind::Binary { left, right, .. }
        | HirExprKind::Index {
            object: left,
            index: right,
        }
        | HirExprKind::Range {
            start: left,
            end: right,
        } => {
            collect_expr_local_sorts(left, ctx)?;
            collect_expr_local_sorts(right, ctx)?;
        }
        HirExprKind::Call { callee, args } => {
            collect_expr_local_sorts(callee, ctx)?;
            for a in args {
                collect_expr_local_sorts(a, ctx)?;
            }
        }
        HirExprKind::StructLit { fields, .. } => {
            for f in fields {
                collect_expr_local_sorts(&f.value, ctx)?;
            }
        }
        HirExprKind::ArrayLit(elems) => {
            for e in elems {
                collect_expr_local_sorts(e, ctx)?;
            }
        }
        HirExprKind::Quantifier { domain, body, .. } => {
            collect_expr_local_sorts(domain, ctx)?;
            collect_expr_local_sorts(body, ctx)?;
        }
        HirExprKind::IntLit(_)
        | HirExprKind::FloatLit(_)
        | HirExprKind::BoolLit(_)
        | HirExprKind::StringLit(_)
        | HirExprKind::Ident(_)
        | HirExprKind::Path(_) => {}
    }
    Ok(())
}

fn pattern_binding_types(scrut_rt: &ResolvedType, path: &[String]) -> Vec<ResolvedType> {
    let path_strs: Vec<&str> = path.iter().map(String::as_str).collect();
    match scrut_rt {
        ResolvedType::Option(inner) => match path_strs.as_slice() {
            ["Some"] | ["Option", "Some"] => vec![(**inner).clone()],
            _ => Vec::new(),
        },
        ResolvedType::Result(ok, err) => match path_strs.as_slice() {
            ["Ok"] | ["Result", "Ok"] => vec![(**ok).clone()],
            ["Err"] | ["Result", "Err"] => vec![(**err).clone()],
            _ => Vec::new(),
        },
        ResolvedType::Enum { variants, .. } => {
            if let Some(vname) = path.last() {
                if let Some(v) = variants.iter().find(|v| &v.name == vname) {
                    return v.fields.clone();
                }
            }
            Vec::new()
        }
        _ => Vec::new(),
    }
}

fn register_local_sort(name: &str, sort: Sort, ctx: &mut EncodeCtx<'_>) -> Result<(), EncodeError> {
    if let Some(existing) = ctx.local_sorts.get(name) {
        if existing != &sort {
            return Err(EncodeError::unsupported(format!(
                "La variable local '{name}' se redeclara con otro sort"
            )));
        }
    } else {
        ctx.local_sorts.insert(name.to_string(), sort.clone());
        ctx.sorts.insert(name.to_string(), sort);
    }
    Ok(())
}

pub fn infer_hir_expr_resolved_type(
    expr: &HirExpr,
    ctx: &EncodeCtx<'_>,
) -> Result<ResolvedType, EncodeError> {
    let env = BTreeMap::new();
    infer_hir_expr_resolved_type_with_env(expr, ctx, &env)
}

fn infer_hir_expr_resolved_type_with_env(
    expr: &HirExpr,
    ctx: &EncodeCtx<'_>,
    env: &BTreeMap<String, ResolvedType>,
) -> Result<ResolvedType, EncodeError> {
    match &expr.kind {
        HirExprKind::IntLit(_) => Ok(int_type(None, None)),
        HirExprKind::FloatLit(_) => Ok(ResolvedType::Scalar {
            sort: Sort::Real,
            bounds: None,
            refinements: Vec::new(),
        }),
        HirExprKind::BoolLit(_) | HirExprKind::Quantifier { .. } => Ok(ResolvedType::Scalar {
            sort: Sort::Bool,
            bounds: None,
            refinements: Vec::new(),
        }),
        HirExprKind::StringLit(_) => Err(EncodeError::unsupported(
            "Literales de cadena no soportados".to_string(),
        )),
        HirExprKind::Ident(name) => {
            if let Some(rt) = env.get(name) {
                return Ok(rt.clone());
            }
            if name == "None"
                && ctx.lookup_var_resolved_type("None").is_none()
                && ctx.lookup_var_sort("None").is_none()
            {
                return Ok(ResolvedType::Option(Box::new(ResolvedType::Unknown)));
            }
            if name == "result" {
                if let Some(rt) = &ctx.result_type {
                    return Ok(rt.clone());
                }
            }
            if let Some(rt) = ctx.lookup_var_resolved_type(name) {
                return Ok(rt.clone());
            }
            let s = ctx.lookup_var_sort(name).unwrap_or(Sort::Int);
            Ok(ResolvedType::Scalar {
                sort: s,
                bounds: None,
                refinements: Vec::new(),
            })
        }
        HirExprKind::Path(segs) => {
            if segs.len() == 2 && segs[0] == "Option" && segs[1] == "None" {
                return Ok(ResolvedType::Option(Box::new(ResolvedType::Unknown)));
            }
            if let Some((rt, _)) = resolve_enum_variant_info(ctx.module, ctx.caller_mod, segs)? {
                return Ok(rt);
            }
            if let Some(first) = segs.first() {
                Ok(ResolvedType::Scalar {
                    sort: Sort::Enum(first.clone()),
                    bounds: None,
                    refinements: Vec::new(),
                })
            } else {
                Ok(int_type(None, None))
            }
        }
        HirExprKind::StructLit { path, .. } => {
            resolve_struct_from_path(ctx.module, ctx.caller_mod, path)
        }
        HirExprKind::FieldAccess { object, field } => {
            let obj_rt = infer_hir_expr_resolved_type_with_env(object, ctx, env)?;
            if let ResolvedType::Struct { fields, .. } = obj_rt {
                if let Some(f) = fields.iter().find(|f| &f.name == field) {
                    return Ok(f.ty.clone());
                }
            }
            Ok(int_type(None, None))
        }
        HirExprKind::Unary { op, expr: inner } => match op {
            UnaryOp::Not => Ok(ResolvedType::Scalar {
                sort: Sort::Bool,
                bounds: None,
                refinements: Vec::new(),
            }),
            UnaryOp::Neg => infer_hir_expr_resolved_type_with_env(inner, ctx, env),
        },
        HirExprKind::Binary { left, op, right } => match op {
            BinaryOp::Implies
            | BinaryOp::Or
            | BinaryOp::And
            | BinaryOp::Eq
            | BinaryOp::Ne
            | BinaryOp::Lt
            | BinaryOp::Le
            | BinaryOp::Gt
            | BinaryOp::Ge => Ok(ResolvedType::Scalar {
                sort: Sort::Bool,
                bounds: None,
                refinements: Vec::new(),
            }),
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Mod => {
                let ls = infer_hir_expr_resolved_type_with_env(left, ctx, env)?;
                let rs = infer_hir_expr_resolved_type_with_env(right, ctx, env)?;
                if matches!(ls.scalar_sort(), Some(Sort::Real))
                    || matches!(rs.scalar_sort(), Some(Sort::Real))
                {
                    Ok(ResolvedType::Scalar {
                        sort: Sort::Real,
                        bounds: None,
                        refinements: Vec::new(),
                    })
                } else {
                    Ok(int_type(None, None))
                }
            }
        },
        HirExprKind::Call { callee, args } => {
            if let Some(target_id) = resolve_callee(ctx.module, ctx.caller_mod, callee) {
                if let Some(node) = ctx.module.get(&target_id) {
                    if let HirNodeKind::Function(f) = &node.kind {
                        if let Some(ret) = &f.return_type {
                            return resolve_type_expr(
                                ctx.module,
                                node.hot_module.as_deref(),
                                ret,
                                0,
                            );
                        }
                    }
                }
            }
            if let HirExprKind::Path(segs) = &callee.kind {
                let strs: Vec<&str> = segs.iter().map(String::as_str).collect();
                match strs.as_slice() {
                    ["Option", "Some"] if args.len() == 1 => {
                        let inner = infer_hir_expr_resolved_type_with_env(&args[0], ctx, env)?;
                        return Ok(ResolvedType::Option(Box::new(inner)));
                    }
                    ["Result", "Ok"] if args.len() == 1 => {
                        let ok = infer_hir_expr_resolved_type_with_env(&args[0], ctx, env)?;
                        return Ok(ResolvedType::Result(
                            Box::new(ok),
                            Box::new(ResolvedType::Unknown),
                        ));
                    }
                    ["Result", "Err"] if args.len() == 1 => {
                        let err = infer_hir_expr_resolved_type_with_env(&args[0], ctx, env)?;
                        return Ok(ResolvedType::Result(
                            Box::new(ResolvedType::Unknown),
                            Box::new(err),
                        ));
                    }
                    _ => {
                        if let Some((rt, _)) =
                            resolve_enum_variant_info(ctx.module, ctx.caller_mod, segs)?
                        {
                            return Ok(rt);
                        }
                    }
                }
            }
            if let HirExprKind::Ident(name) = &callee.kind {
                if !env.contains_key(name)
                    && ctx.lookup_var_sort(name).is_none()
                    && ctx.lookup_var_resolved_type(name).is_none()
                {
                    match name.as_str() {
                        "Some" if args.len() == 1 => {
                            let inner = infer_hir_expr_resolved_type_with_env(&args[0], ctx, env)?;
                            return Ok(ResolvedType::Option(Box::new(inner)));
                        }
                        "Ok" if args.len() == 1 => {
                            let ok = infer_hir_expr_resolved_type_with_env(&args[0], ctx, env)?;
                            return Ok(ResolvedType::Result(
                                Box::new(ok),
                                Box::new(ResolvedType::Unknown),
                            ));
                        }
                        "Err" if args.len() == 1 => {
                            let err = infer_hir_expr_resolved_type_with_env(&args[0], ctx, env)?;
                            return Ok(ResolvedType::Result(
                                Box::new(ResolvedType::Unknown),
                                Box::new(err),
                            ));
                        }
                        _ => {}
                    }
                }
                if name == "len" && args.len() == 1 {
                    return Ok(int_type(None, None));
                }
                if name == "max" || name == "min" {
                    let mut is_real = false;
                    for a in args {
                        if matches!(
                            infer_hir_expr_resolved_type_with_env(a, ctx, env)?.scalar_sort(),
                            Some(Sort::Real)
                        ) {
                            is_real = true;
                        }
                    }
                    return Ok(ResolvedType::Scalar {
                        sort: if is_real { Sort::Real } else { Sort::Int },
                        bounds: None,
                        refinements: Vec::new(),
                    });
                }
                if name == "abs" {
                    return if let Some(a) = args.first() {
                        infer_hir_expr_resolved_type_with_env(a, ctx, env)
                    } else {
                        Ok(int_type(None, None))
                    };
                }
                if matches!(
                    name.as_str(),
                    "arena_alloc_array"
                        | "arena_clone_str"
                        | "arena_concat_str"
                        | "str_len"
                        | "str_eq"
                        | "str_starts_with"
                ) {
                    return Err(EncodeError::unsupported(format!(
                        "Builtin '{name}' aún no soportado por el verificador"
                    )));
                }
            }
            Ok(int_type(None, None))
        }
        HirExprKind::ArrayLit(elems) => {
            let elem_sort = if let Some(first) = elems.first() {
                infer_hir_expr_resolved_type_with_env(first, ctx, env)?
                    .to_sort()
                    .unwrap_or(Sort::Int)
            } else {
                Sort::Int
            };
            Ok(ResolvedType::Array {
                elem_sort,
                elem_bounds: None,
                elem_refinements: Vec::new(),
            })
        }
        HirExprKind::Index { object, .. } => {
            match infer_hir_expr_resolved_type_with_env(object, ctx, env)? {
                ResolvedType::Array { elem_sort, .. } => Ok(ResolvedType::Scalar {
                    sort: elem_sort,
                    bounds: None,
                    refinements: Vec::new(),
                }),
                _ => Ok(int_type(None, None)),
            }
        }
        HirExprKind::Match { scrutinee, arms } => {
            let scrut_rt = infer_hir_expr_resolved_type_with_env(scrutinee, ctx, env)?;
            let mut acc: Option<ResolvedType> = None;
            for arm in arms {
                let mut arm_env = env.clone();
                if let PatternKind::Variant { path, bindings } = &arm.pattern.kind {
                    let binding_types = pattern_binding_types(&scrut_rt, path);
                    for (b, bty) in bindings.iter().zip(binding_types) {
                        if let PatternBindingKind::Ident(b_name) = &b.kind {
                            arm_env.insert(b_name.clone(), bty);
                        }
                    }
                }
                if let HirMatchArmBody::Expr(e) = &arm.body {
                    let rt = infer_hir_expr_resolved_type_with_env(e, ctx, &arm_env)?;
                    acc = Some(match acc {
                        None => rt,
                        Some(prev) => unify_resolved_types(&prev, &rt).unwrap_or(prev),
                    });
                }
            }
            Ok(acc.unwrap_or_else(|| int_type(None, None)))
        }
        HirExprKind::Try { expr: inner } => {
            match infer_hir_expr_resolved_type_with_env(inner, ctx, env)? {
                ResolvedType::Option(ok) | ResolvedType::Result(ok, _) => Ok(*ok),
                _ => Ok(ResolvedType::Unknown),
            }
        }
        HirExprKind::Range { .. } => Err(EncodeError::unsupported(
            "Rango 'start..end' solo válido dentro de 'for' o cuantificadores".to_string(),
        )),
    }
}

/// Codifica una expresión HIR escalar en un `Term` y la lista de llamadas encontradas.
pub fn encode_expr(
    expr: &HirExpr,
    ctx: &mut EncodeCtx<'_>,
    allow_calls: bool,
) -> Result<(Term, Vec<CallSite>), EncodeError> {
    let (val, calls) = encode_expr_val(expr, ctx, allow_calls)?;
    Ok((val.into_scalar()?, calls))
}

/// Codifica una expresión HIR pura en `EncodedValue` (escalar o compuesto aplanado).
pub fn encode_expr_val(
    expr: &HirExpr,
    ctx: &mut EncodeCtx<'_>,
    allow_calls: bool,
) -> Result<(EncodedValue, Vec<CallSite>), EncodeError> {
    match &expr.kind {
        HirExprKind::IntLit(v) => Ok((EncodedValue::Scalar(Term::Int(*v as i128)), Vec::new())),
        HirExprKind::FloatLit(v) => {
            let r = Rational::from_f64_literal(*v).ok_or_else(|| {
                EncodeError::unsupported(format!("Literal flotante no representable: {v}"))
            })?;
            Ok((EncodedValue::Scalar(Term::Real(r)), Vec::new()))
        }
        HirExprKind::BoolLit(b) => Ok((EncodedValue::Scalar(Term::Bool(*b)), Vec::new())),
        HirExprKind::StringLit(_) => Err(EncodeError::unsupported(
            "Literales de cadena no soportados por el verificador".to_string(),
        )),
        HirExprKind::Ident(name) => {
            if name == "self" {
                let t = ctx.self_var.clone().ok_or_else(|| {
                    EncodeError::unsupported("'self' solo es válido dentro de un refinamiento")
                })?;
                return Ok((EncodedValue::Scalar(t), Vec::new()));
            }
            if name == "result" {
                if !ctx.allow_result {
                    return Err(EncodeError::unsupported(
                        "'result' solo es válido dentro de postcondiciones 'ensures'",
                    ));
                }
                if let Some(rt) = &ctx.result_type {
                    return Ok((EncodedValue::from_var_and_type("result", rt), Vec::new()));
                }
                return Ok((
                    EncodedValue::Scalar(Term::Var("result".to_string())),
                    Vec::new(),
                ));
            }
            if name == "None"
                && ctx.lookup_var_resolved_type("None").is_none()
                && ctx.lookup_var_sort("None").is_none()
            {
                let mut leaves = BTreeMap::new();
                leaves.insert("tag".to_string(), Term::Int(0));
                return Ok((EncodedValue::Composite { ty: None, leaves }, Vec::new()));
            }
            if let Some(rt) = ctx.lookup_var_resolved_type(name) {
                return Ok((EncodedValue::from_var_and_type(name, rt), Vec::new()));
            }
            Ok((EncodedValue::Scalar(Term::Var(name.clone())), Vec::new()))
        }
        HirExprKind::FieldAccess { object, field } => {
            let (obj_val, calls) = encode_expr_val(object, ctx, allow_calls)?;
            let val = extract_field_value(&obj_val, field)?;
            Ok((val, calls))
        }
        HirExprKind::Path(segs) => {
            if segs.len() == 2 && segs[0] == "Option" && segs[1] == "None" {
                let mut leaves = BTreeMap::new();
                leaves.insert("tag".to_string(), Term::Int(0));
                return Ok((EncodedValue::Composite { ty: None, leaves }, Vec::new()));
            }
            if let Some((rt, vi)) = resolve_enum_variant_info(ctx.module, ctx.caller_mod, segs)? {
                if let ResolvedType::Enum { variants, .. } = &rt {
                    if !variants[vi].fields.is_empty() {
                        return Err(EncodeError::unsupported(format!(
                            "La variante '{}::{}' requiere argumentos",
                            segs[..segs.len() - 1].join("::"),
                            variants[vi].name
                        )));
                    }
                    let mut leaves = BTreeMap::new();
                    leaves.insert("tag".to_string(), Term::Int(vi as i128));
                    return Ok((
                        EncodedValue::Composite {
                            ty: Some(rt),
                            leaves,
                        },
                        Vec::new(),
                    ));
                }
            }
            let key = segs.join("::");
            let id = ctx.enums.register(&key);
            Ok((EncodedValue::Scalar(Term::Int(id)), Vec::new()))
        }
        HirExprKind::StructLit { path, fields } => {
            let struct_rt = resolve_struct_from_path(ctx.module, ctx.caller_mod, path)?;
            let ResolvedType::Struct {
                fields: decl_fields,
                ..
            } = &struct_rt
            else {
                unreachable!()
            };
            let mut all_calls = Vec::new();
            let mut leaves = BTreeMap::new();
            for f in fields {
                let (fval, calls) = encode_expr_val(&f.value, ctx, allow_calls)?;
                all_calls.extend(calls);
                if let Some(df) = decl_fields.iter().find(|df| df.name == f.name) {
                    let sub_leaves = materialize_leaves(&fval, &df.ty)?;
                    for (suf, t) in sub_leaves {
                        leaves.insert(join_leaf(&f.name, &suf), t);
                    }
                } else {
                    return Err(EncodeError::unsupported(format!(
                        "Campo desconocido '{}' en literal struct",
                        f.name
                    )));
                }
            }
            Ok((
                EncodedValue::Composite {
                    ty: Some(struct_rt),
                    leaves,
                },
                all_calls,
            ))
        }
        HirExprKind::Unary { op, expr: inner } => {
            let (t, calls) = encode_expr(inner, ctx, allow_calls)?;
            let out = match op {
                UnaryOp::Not => !t,
                UnaryOp::Neg => Term::Neg(Box::new(t)),
            };
            Ok((EncodedValue::Scalar(out), calls))
        }
        HirExprKind::Binary { left, op, right } => {
            let (lt, mut calls) = encode_expr(left, ctx, allow_calls)?;
            let pushed_guard = match op {
                BinaryOp::And | BinaryOp::Implies => {
                    ctx.guards.push(lt.clone());
                    true
                }
                BinaryOp::Or => {
                    ctx.guards.push(!lt.clone());
                    true
                }
                _ => false,
            };
            let right_res = encode_expr(right, ctx, allow_calls);
            if pushed_guard {
                ctx.guards.pop();
            }
            let (rt, rcalls) = right_res?;
            calls.extend(rcalls);
            let term = match op {
                BinaryOp::Implies => Term::implies(lt, rt),
                BinaryOp::Or => Term::or(lt, rt),
                BinaryOp::And => Term::and(lt, rt),
                BinaryOp::Eq => Term::cmp(CmpOp::Eq, lt, rt),
                BinaryOp::Ne => Term::cmp(CmpOp::Ne, lt, rt),
                BinaryOp::Lt => Term::cmp(CmpOp::Lt, lt, rt),
                BinaryOp::Le => Term::cmp(CmpOp::Le, lt, rt),
                BinaryOp::Gt => Term::cmp(CmpOp::Gt, lt, rt),
                BinaryOp::Ge => Term::cmp(CmpOp::Ge, lt, rt),
                BinaryOp::Add => Term::arith(ArithOp::Add, lt, rt),
                BinaryOp::Sub => Term::arith(ArithOp::Sub, lt, rt),
                BinaryOp::Mul => Term::arith(ArithOp::Mul, lt, rt),
                BinaryOp::Div => Term::arith(ArithOp::Div, lt, rt),
                BinaryOp::Mod => Term::arith(ArithOp::Mod, lt, rt),
            };
            Ok((EncodedValue::Scalar(term), calls))
        }
        HirExprKind::Call { callee, args } => {
            let mut all_calls = Vec::new();
            let mut arg_vals = Vec::with_capacity(args.len());
            for arg in args {
                let (v, c) = encode_expr_val(arg, ctx, allow_calls)?;
                all_calls.extend(c);
                arg_vals.push(v);
            }
            let (res_val, call_sites) =
                encode_call_vals(expr, callee, &arg_vals, ctx, allow_calls)?;
            all_calls.extend(call_sites);
            Ok((res_val, all_calls))
        }
        HirExprKind::ArrayLit(elems) => {
            let lit_id = ctx.array_lit_counter;
            ctx.array_lit_counter += 1;
            let base_name = format!("arr#lit#{lit_id}");
            let mut elem_sort = Sort::Int;
            let mut calls = Vec::new();
            let mut elem_terms = Vec::with_capacity(elems.len());
            for (i, e) in elems.iter().enumerate() {
                let (t, c) = encode_expr(e, ctx, allow_calls)?;
                if i == 0 {
                    elem_sort = t.infer_sort(ctx.sorts);
                }
                calls.extend(c);
                elem_terms.push(t);
            }
            ctx.sorts
                .insert(base_name.clone(), Sort::Array(Box::new(elem_sort)));
            ctx.array_lit_lens.insert(base_name.clone(), elems.len());
            let mut acc = Term::Var(base_name);
            for (i, val) in elem_terms.into_iter().enumerate() {
                acc = Term::Store(Box::new(acc), Box::new(Term::Int(i as i128)), Box::new(val));
            }
            Ok((EncodedValue::Scalar(acc), calls))
        }
        HirExprKind::Index { object, index } => {
            let (arr_t, mut calls) = encode_expr(object, ctx, allow_calls)?;
            let (idx_t, icalls) = encode_expr(index, ctx, allow_calls)?;
            calls.extend(icalls);
            let b_idx = ctx.bounds_counter;
            ctx.bounds_counter += 1;
            ctx.recorded_bounds.push(PendingBoundsSite {
                index: b_idx,
                idx: idx_t.clone(),
                len: Term::ArrayLen(Box::new(arr_t.clone())),
                guards: ctx.guards.clone(),
                span: expr.span.clone(),
            });
            Ok((
                EncodedValue::Scalar(Term::Select(Box::new(arr_t), Box::new(idx_t))),
                calls,
            ))
        }
        HirExprKind::Match { scrutinee, arms } => {
            let (scrut_val, mut all_calls) = encode_expr_val(scrutinee, ctx, allow_calls)?;
            if arms.is_empty() {
                return Err(EncodeError::unsupported("Expresión 'match' sin brazos"));
            }

            let mut running_uncovered = Term::Bool(true);
            let mut prior_conds: Vec<Term> = Vec::new();
            let mut arm_entries: Vec<(Term, EncodedValue)> = Vec::with_capacity(arms.len());

            for arm in arms {
                let (arm_cond, bindings) = decode_match_pattern(&scrut_val, &arm.pattern, ctx)?;
                let guard_i = if is_disjoint_from_all(&arm_cond, &prior_conds) {
                    arm_cond.clone()
                } else {
                    Term::and(running_uncovered.clone(), arm_cond.clone())
                };
                prior_conds.push(arm_cond.clone());
                running_uncovered = Term::and(running_uncovered, !arm_cond);

                let HirMatchArmBody::Expr(arm_expr) = &arm.body else {
                    return Err(EncodeError::unsupported(
                        "Brazo de bloque en 'match' dentro de contrato no soportado",
                    ));
                };

                let mut saved_types = Vec::new();
                let mut saved_sorts = Vec::new();
                let mut subst_map = BTreeMap::new();

                for (b_name, b_ty, b_val) in bindings {
                    if let Some(ty) = b_ty {
                        saved_types.push((
                            b_name.clone(),
                            ctx.local_types.insert(b_name.clone(), ty.clone()),
                        ));
                    }
                    match &b_val {
                        EncodedValue::Scalar(t) => {
                            let s = t.infer_sort(ctx.sorts);
                            saved_sorts.push((b_name.clone(), ctx.sorts.insert(b_name.clone(), s)));
                            subst_map.insert(b_name, t.clone());
                        }
                        EncodedValue::Composite { ty, leaves } => {
                            for (suf, t) in leaves {
                                let full = join_leaf(&b_name, suf);
                                let s = t.infer_sort(ctx.sorts);
                                saved_sorts.push((full.clone(), ctx.sorts.insert(full.clone(), s)));
                                subst_map.insert(full, t.clone());
                            }
                            if let Some(rt) = ty {
                                for leaf in rt.leaves() {
                                    let full = join_leaf(&b_name, &leaf.suffix);
                                    subst_map
                                        .entry(full)
                                        .or_insert_with(|| default_term_for_sort(&leaf.sort));
                                }
                            }
                        }
                    }
                }

                let bounds_mark = ctx.recorded_bounds.len();
                ctx.guards.push(guard_i.clone());
                let arm_res = encode_expr_val(arm_expr, ctx, allow_calls);
                ctx.guards.pop();

                for (k, prev) in saved_sorts.into_iter().rev() {
                    match prev {
                        Some(s) => {
                            ctx.sorts.insert(k, s);
                        }
                        None => {
                            ctx.sorts.remove(&k);
                        }
                    }
                }
                for (k, prev) in saved_types.into_iter().rev() {
                    match prev {
                        Some(t) => {
                            ctx.local_types.insert(k, t);
                        }
                        None => {
                            ctx.local_types.remove(&k);
                        }
                    }
                }

                let (mut arm_val, mut arm_calls) = arm_res?;
                if !subst_map.is_empty() {
                    arm_val = substitute_encoded_value(arm_val, &subst_map);
                    for c in &mut arm_calls {
                        c.pre = c.pre.substitute_many(&subst_map);
                        c.post = c.post.substitute_many(&subst_map);
                    }
                    for site in &mut ctx.recorded_bounds[bounds_mark..] {
                        site.substitute_many(&subst_map);
                    }
                }
                all_calls.extend(arm_calls);
                arm_entries.push((guard_i, arm_val));
            }

            let combined = combine_match_arm_values(arm_entries, ctx.sorts)?;
            Ok((combined, all_calls))
        }
        HirExprKind::Try { .. } => Err(EncodeError::unsupported(
            "Operador '?' no soportado dentro de expresiones puras o contratos",
        )),
        HirExprKind::Range { .. } => Err(EncodeError::unsupported(
            "Expresión de rango 'start..end' solo válida en 'for' o cuantificadores".to_string(),
        )),
        HirExprKind::Quantifier {
            kind,
            binding,
            domain,
            body,
        } => {
            let HirExprKind::Range { start, end } = &domain.kind else {
                return Err(EncodeError::unsupported(
                    "El dominio del cuantificador debe ser un rango 'start..end'".to_string(),
                ));
            };
            let (start_t, mut calls) = encode_expr(start, ctx, allow_calls)?;
            let (end_t, ecalls) = encode_expr(end, ctx, allow_calls)?;
            calls.extend(ecalls);

            let outer_guard_len = ctx.guards.len();
            let mark = ctx.recorded_bounds.len();

            let bound_var = Term::Var(binding.clone());
            let dom_guard = Term::and(
                Term::cmp(CmpOp::Le, start_t.clone(), bound_var.clone()),
                Term::cmp(CmpOp::Lt, bound_var, end_t.clone()),
            );
            ctx.guards.push(dom_guard);

            let prev_sort = ctx.sorts.insert(binding.clone(), Sort::Int);
            let prev_local = ctx.local_sorts.insert(binding.clone(), Sort::Int);
            let body_res = encode_expr(body, ctx, allow_calls);
            match prev_sort {
                Some(s) => {
                    ctx.sorts.insert(binding.clone(), s);
                }
                None => {
                    ctx.sorts.remove(binding);
                }
            }
            match prev_local {
                Some(s) => {
                    ctx.local_sorts.insert(binding.clone(), s);
                }
                None => {
                    ctx.local_sorts.remove(binding);
                }
            }
            ctx.guards.truncate(outer_guard_len);

            let (body_t, bcalls) = body_res?;
            calls.extend(bcalls);

            for site in &mut ctx.recorded_bounds[mark..] {
                let fresh = format!("{binding}#q#{}", ctx.bounds_var_counter);
                ctx.bounds_var_counter += 1;
                ctx.sorts.insert(fresh.clone(), Sort::Int);
                let fresh_term = Term::Var(fresh);
                site.idx = site.idx.substitute(binding, &fresh_term);
                site.len = site.len.substitute(binding, &fresh_term);
                for g in &mut site.guards[outer_guard_len..] {
                    *g = g.substitute(binding, &fresh_term);
                }
            }

            Ok((
                EncodedValue::Scalar(Term::Quantifier {
                    kind: *kind,
                    var: binding.clone(),
                    start: Box::new(start_t),
                    end: Box::new(end_t),
                    body: Box::new(body_t),
                }),
                calls,
            ))
        }
    }
}

/// Devuelve `true` si `cond` implica lógicamente la negación de todas las condiciones en `priors`.
pub fn is_disjoint_from_all(cond: &Term, priors: &[Term]) -> bool {
    if priors.is_empty() {
        return true;
    }
    priors.iter().all(|p| are_terms_disjoint(cond, p))
}

fn are_terms_disjoint(a: &Term, b: &Term) -> bool {
    match (a, b) {
        (Term::Cmp(CmpOp::Eq, la, ra), Term::Cmp(CmpOp::Eq, lb, rb)) if la == lb => {
            matches!((ra.as_ref(), rb.as_ref()), (Term::Int(x), Term::Int(y)) if x != y)
        }
        (Term::Var(va), Term::Not(nb)) => matches!(nb.as_ref(), Term::Var(vb) if va == vb),
        (Term::Not(na), Term::Var(vb)) => matches!(na.as_ref(), Term::Var(va) if va == vb),
        _ => false,
    }
}

pub fn extract_field_value(
    obj_val: &EncodedValue,
    field: &str,
) -> Result<EncodedValue, EncodeError> {
    let EncodedValue::Composite { ty, leaves } = obj_val else {
        return Err(EncodeError::unsupported(format!(
            "Acceso al campo '.{field}' sobre valor no compuesto"
        )));
    };

    if let Some(ResolvedType::Struct { fields, .. }) = ty {
        if let Some(f) = fields.iter().find(|f| f.name == field) {
            if f.ty.is_composite() {
                let prefix = format!("{field}.");
                let mut sub_leaves = BTreeMap::new();
                for (k, v) in leaves {
                    if let Some(rest) = k.strip_prefix(&prefix) {
                        sub_leaves.insert(rest.to_string(), v.clone());
                    }
                }
                return Ok(EncodedValue::Composite {
                    ty: Some(f.ty.clone()),
                    leaves: sub_leaves,
                });
            }
            let term = leaves
                .get(field)
                .cloned()
                .ok_or_else(|| EncodeError::unsupported(format!("Campo '{field}' faltante")))?;
            return Ok(EncodedValue::Scalar(term));
        }
    }

    if let Some(t) = leaves.get(field) {
        return Ok(EncodedValue::Scalar(t.clone()));
    }
    let prefix = format!("{field}.");
    let mut sub_leaves = BTreeMap::new();
    for (k, v) in leaves {
        if let Some(rest) = k.strip_prefix(&prefix) {
            sub_leaves.insert(rest.to_string(), v.clone());
        }
    }
    if !sub_leaves.is_empty() {
        return Ok(EncodedValue::Composite {
            ty: None,
            leaves: sub_leaves,
        });
    }
    Err(EncodeError::unsupported(format!(
        "Campo '{field}' no encontrado en el tipo compuesto"
    )))
}

pub fn substitute_encoded_value(val: EncodedValue, map: &BTreeMap<String, Term>) -> EncodedValue {
    match val {
        EncodedValue::Scalar(t) => EncodedValue::Scalar(t.substitute_many(map)),
        EncodedValue::Composite { ty, leaves } => EncodedValue::Composite {
            ty,
            leaves: leaves
                .into_iter()
                .map(|(k, t)| (k, t.substitute_many(map)))
                .collect(),
        },
    }
}

/// Bindings extraídos al decodificar un patrón de `match`.
pub type PatternBindings = Vec<(String, Option<ResolvedType>, EncodedValue)>;

/// Decodifica un patrón de `match` contra `scrut_val`, devolviendo `(condición_match, bindings)`.
pub fn decode_match_pattern(
    scrut_val: &EncodedValue,
    pattern: &blodus_ast::Pattern,
    ctx: &mut EncodeCtx<'_>,
) -> Result<(Term, PatternBindings), EncodeError> {
    match &pattern.kind {
        PatternKind::Wildcard => Ok((Term::Bool(true), Vec::new())),
        PatternKind::BoolLit(b) => {
            let t = scrut_val.clone().into_scalar()?;
            let cond = if *b { t } else { !t };
            Ok((cond, Vec::new()))
        }
        PatternKind::IntLit(n) => {
            let t = scrut_val.clone().into_scalar()?;
            Ok((Term::eq(t, Term::Int(*n as i128)), Vec::new()))
        }
        PatternKind::Variant { path, bindings } => {
            let path_strs: Vec<&str> = path.iter().map(String::as_str).collect();
            match scrut_val {
                EncodedValue::Scalar(t) => {
                    if !bindings.is_empty() {
                        return Err(EncodeError::unsupported(
                            "Patrón con payload sobre tipo escalar/unitario no soportado",
                        ));
                    }
                    let key = path.join("::");
                    let id = ctx.enums.register(&key);
                    Ok((Term::eq(t.clone(), Term::Int(id)), Vec::new()))
                }
                EncodedValue::Composite { ty, leaves } => {
                    let tag_t = leaves.get("tag").cloned().ok_or_else(|| {
                        EncodeError::unsupported("Match sobre struct no soportado")
                    })?;

                    if matches!(path_strs.as_slice(), ["Some"] | ["Option", "Some"]) {
                        let inner_ty = match ty {
                            Some(ResolvedType::Option(inner))
                                if !matches!(**inner, ResolvedType::Unknown) =>
                            {
                                Some((**inner).clone())
                            }
                            _ => None,
                        };
                        let cond = Term::eq(tag_t, Term::Int(1));
                        let mut out_bindings = Vec::new();
                        if let Some(b) = bindings.first() {
                            if let PatternBindingKind::Ident(b_name) = &b.kind {
                                let b_val =
                                    extract_payload_prefix(leaves, "some", inner_ty.as_ref());
                                out_bindings.push((b_name.clone(), inner_ty, b_val));
                            }
                        }
                        return Ok((cond, out_bindings));
                    }
                    if matches!(path_strs.as_slice(), ["None"] | ["Option", "None"]) {
                        return Ok((Term::eq(tag_t, Term::Int(0)), Vec::new()));
                    }
                    if matches!(path_strs.as_slice(), ["Ok"] | ["Result", "Ok"]) {
                        let ok_ty = match ty {
                            Some(ResolvedType::Result(ok, _))
                                if !matches!(**ok, ResolvedType::Unknown) =>
                            {
                                Some((**ok).clone())
                            }
                            _ => None,
                        };
                        let cond = Term::eq(tag_t, Term::Int(0));
                        let mut out_bindings = Vec::new();
                        if let Some(b) = bindings.first() {
                            if let PatternBindingKind::Ident(b_name) = &b.kind {
                                let b_val = extract_payload_prefix(leaves, "ok", ok_ty.as_ref());
                                out_bindings.push((b_name.clone(), ok_ty, b_val));
                            }
                        }
                        return Ok((cond, out_bindings));
                    }
                    if matches!(path_strs.as_slice(), ["Err"] | ["Result", "Err"]) {
                        let err_ty = match ty {
                            Some(ResolvedType::Result(_, err))
                                if !matches!(**err, ResolvedType::Unknown) =>
                            {
                                Some((**err).clone())
                            }
                            _ => None,
                        };
                        let cond = Term::eq(tag_t, Term::Int(1));
                        let mut out_bindings = Vec::new();
                        if let Some(b) = bindings.first() {
                            if let PatternBindingKind::Ident(b_name) = &b.kind {
                                let b_val = extract_payload_prefix(leaves, "err", err_ty.as_ref());
                                out_bindings.push((b_name.clone(), err_ty, b_val));
                            }
                        }
                        return Ok((cond, out_bindings));
                    }

                    if let Some(ResolvedType::Enum { variants, .. }) = ty {
                        let vname = path
                            .last()
                            .ok_or_else(|| EncodeError::unsupported("Patrón de variante vacío"))?;
                        let Some((vi, var)) =
                            variants.iter().enumerate().find(|(_, v)| &v.name == vname)
                        else {
                            return Err(EncodeError::unsupported(format!(
                                "Variante '{}' no encontrada en enum",
                                path.join("::")
                            )));
                        };
                        let cond = Term::eq(tag_t, Term::Int(vi as i128));
                        let mut out_bindings = Vec::new();
                        for (fi, (b, fty)) in bindings.iter().zip(var.fields.iter()).enumerate() {
                            if let PatternBindingKind::Ident(b_name) = &b.kind {
                                let prefix = format!("v{vi}.{fi}");
                                let b_val = extract_payload_prefix(leaves, &prefix, Some(fty));
                                out_bindings.push((b_name.clone(), Some(fty.clone()), b_val));
                            }
                        }
                        return Ok((cond, out_bindings));
                    }

                    Err(EncodeError::unsupported(format!(
                        "Patrón '{}' no soportado para el escrutador dado",
                        path.join("::")
                    )))
                }
            }
        }
    }
}

pub fn extract_payload_prefix(
    leaves: &BTreeMap<String, Term>,
    prefix: &str,
    ty: Option<&ResolvedType>,
) -> EncodedValue {
    match ty {
        Some(rt) if rt.is_composite() => {
            let dot_prefix = format!("{prefix}.");
            let mut sub = BTreeMap::new();
            for (k, v) in leaves {
                if let Some(rest) = k.strip_prefix(&dot_prefix) {
                    sub.insert(rest.to_string(), v.clone());
                }
            }
            for leaf in rt.leaves() {
                sub.entry(leaf.suffix)
                    .or_insert_with(|| default_term_for_sort(&leaf.sort));
            }
            EncodedValue::Composite {
                ty: Some(rt.clone()),
                leaves: sub,
            }
        }
        Some(rt) => {
            let sort = rt.to_sort().unwrap_or(Sort::Int);
            let t = leaves
                .get(prefix)
                .cloned()
                .unwrap_or_else(|| default_term_for_sort(&sort));
            EncodedValue::Scalar(t)
        }
        None => {
            if let Some(t) = leaves.get(prefix) {
                EncodedValue::Scalar(t.clone())
            } else {
                let dot_prefix = format!("{prefix}.");
                let mut sub = BTreeMap::new();
                for (k, v) in leaves {
                    if let Some(rest) = k.strip_prefix(&dot_prefix) {
                        sub.insert(rest.to_string(), v.clone());
                    }
                }
                if !sub.is_empty() {
                    EncodedValue::Composite {
                        ty: None,
                        leaves: sub,
                    }
                } else {
                    EncodedValue::Scalar(Term::Int(0))
                }
            }
        }
    }
}

fn collect_known_leaf_sorts(rt: &ResolvedType, prefix: &str, out: &mut BTreeMap<String, Sort>) {
    match rt {
        ResolvedType::Unknown => {}
        ResolvedType::Scalar { sort, .. } => {
            out.insert(prefix.to_string(), sort.clone());
        }
        ResolvedType::Array { elem_sort, .. } => {
            out.insert(prefix.to_string(), Sort::Array(Box::new(elem_sort.clone())));
        }
        ResolvedType::Struct { fields, .. } => {
            for f in fields {
                let sub = join_leaf(prefix, &f.name);
                collect_known_leaf_sorts(&f.ty, &sub, out);
            }
        }
        ResolvedType::Option(inner) => {
            out.insert(join_leaf(prefix, "tag"), Sort::Int);
            let sub = join_leaf(prefix, "some");
            collect_known_leaf_sorts(inner, &sub, out);
        }
        ResolvedType::Result(ok, err) => {
            out.insert(join_leaf(prefix, "tag"), Sort::Int);
            let sub_ok = join_leaf(prefix, "ok");
            collect_known_leaf_sorts(ok, &sub_ok, out);
            let sub_err = join_leaf(prefix, "err");
            collect_known_leaf_sorts(err, &sub_err, out);
        }
        ResolvedType::Enum { variants, .. } => {
            out.insert(join_leaf(prefix, "tag"), Sort::Int);
            for (vi, var) in variants.iter().enumerate() {
                for (fi, fty) in var.fields.iter().enumerate() {
                    let sub = join_leaf(prefix, &format!("v{vi}.{fi}"));
                    collect_known_leaf_sorts(fty, &sub, out);
                }
            }
        }
    }
}

fn combine_match_arm_values(
    mut entries: Vec<(Term, EncodedValue)>,
    sorts: &BTreeMap<String, Sort>,
) -> Result<EncodedValue, EncodeError> {
    if entries.is_empty() {
        return Err(EncodeError::unsupported("Match sin brazos"));
    }
    let any_composite = entries
        .iter()
        .any(|(_, v)| matches!(v, EncodedValue::Composite { .. }));

    if !any_composite {
        let (_, last_v) = entries.pop().unwrap();
        let mut acc = last_v.into_scalar()?;
        for (guard, val) in entries.into_iter().rev() {
            let t = val.into_scalar()?;
            acc = Term::Ite(Box::new(guard), Box::new(t), Box::new(acc));
        }
        return Ok(EncodedValue::Scalar(acc));
    }

    let mut unified_ty: Option<ResolvedType> = None;
    let mut all_suffixes = std::collections::BTreeSet::new();
    for (_, val) in &entries {
        let EncodedValue::Composite { ty, leaves } = val else {
            return Err(EncodeError::unsupported(
                "Brazos de 'match' mezclan escalares y compuestos",
            ));
        };
        if let Some(rt) = ty {
            unified_ty = Some(match unified_ty {
                None => rt.clone(),
                Some(prev) => unify_resolved_types(&prev, rt).unwrap_or(prev),
            });
        }
        for k in leaves.keys() {
            all_suffixes.insert(k.clone());
        }
    }

    let mut sort_by_suffix: BTreeMap<String, Sort> = BTreeMap::new();
    if let Some(rt) = &unified_ty {
        collect_known_leaf_sorts(rt, "", &mut sort_by_suffix);
        for leaf in rt.leaves() {
            all_suffixes.insert(leaf.suffix);
        }
    }
    for (_, val) in &entries {
        if let EncodedValue::Composite { leaves, .. } = val {
            for (suf, t) in leaves {
                sort_by_suffix
                    .entry(suf.clone())
                    .or_insert_with(|| t.infer_sort(sorts));
            }
        }
    }

    let mut out_leaves = BTreeMap::new();
    for suf in all_suffixes {
        let default_t = sort_by_suffix
            .get(&suf)
            .map(default_term_for_sort)
            .unwrap_or(Term::Int(0));
        let mut acc = entries
            .last()
            .and_then(|(_, v)| match v {
                EncodedValue::Composite { leaves, .. } => leaves.get(&suf).cloned(),
                _ => None,
            })
            .unwrap_or_else(|| default_t.clone());
        for (guard, val) in entries[..entries.len() - 1].iter().rev() {
            let t = match val {
                EncodedValue::Composite { leaves, .. } => leaves
                    .get(&suf)
                    .cloned()
                    .unwrap_or_else(|| default_t.clone()),
                _ => unreachable!(),
            };
            acc = Term::Ite(Box::new(guard.clone()), Box::new(t), Box::new(acc));
        }
        out_leaves.insert(suf, acc);
    }

    Ok(EncodedValue::Composite {
        ty: unified_ty,
        leaves: out_leaves,
    })
}

/// Codifica una llamada con argumentos ya evaluados a `EncodedValue`.
pub fn encode_call_vals(
    call_expr: &HirExpr,
    callee: &HirExpr,
    arg_vals: &[EncodedValue],
    ctx: &mut EncodeCtx<'_>,
    allow_calls: bool,
) -> Result<(EncodedValue, Vec<CallSite>), EncodeError> {
    if let Some(target_id) = resolve_callee(ctx.module, ctx.caller_mod, callee) {
        if !allow_calls {
            return Err(EncodeError::unsupported(
                "Llamadas a funciones de usuario dentro de contratos no soportadas".to_string(),
            ));
        }
        return encode_user_call_vals(call_expr, target_id, arg_vals, ctx);
    }

    if let HirExprKind::Path(segs) = &callee.kind {
        let strs: Vec<&str> = segs.iter().map(String::as_str).collect();
        match strs.as_slice() {
            ["Option", "Some"] if arg_vals.len() == 1 => {
                return Ok((build_option_some(&arg_vals[0], ctx.sorts), Vec::new()));
            }
            ["Result", "Ok"] if arg_vals.len() == 1 => {
                return Ok((build_result_ok(&arg_vals[0], ctx.sorts), Vec::new()));
            }
            ["Result", "Err"] if arg_vals.len() == 1 => {
                return Ok((build_result_err(&arg_vals[0], ctx.sorts), Vec::new()));
            }
            _ => {
                if let Some((rt, vi)) = resolve_enum_variant_info(ctx.module, ctx.caller_mod, segs)?
                {
                    return Ok((build_enum_variant(rt, vi, arg_vals)?, Vec::new()));
                }
            }
        }
    }

    if let HirExprKind::Ident(name) = &callee.kind {
        if ctx.lookup_var_sort(name).is_none() && ctx.lookup_var_resolved_type(name).is_none() {
            match name.as_str() {
                "Some" if arg_vals.len() == 1 => {
                    return Ok((build_option_some(&arg_vals[0], ctx.sorts), Vec::new()));
                }
                "Ok" if arg_vals.len() == 1 => {
                    return Ok((build_result_ok(&arg_vals[0], ctx.sorts), Vec::new()));
                }
                "Err" if arg_vals.len() == 1 => {
                    return Ok((build_result_err(&arg_vals[0], ctx.sorts), Vec::new()));
                }
                _ => {}
            }
        }
        if name == "len" && arg_vals.len() == 1 {
            let arr_t = arg_vals[0].clone().into_scalar()?;
            return Ok((
                EncodedValue::Scalar(Term::ArrayLen(Box::new(arr_t))),
                Vec::new(),
            ));
        }
        if (name == "max" || name == "min") && arg_vals.len() == 2 {
            let a = arg_vals[0].clone().into_scalar()?;
            let b = arg_vals[1].clone().into_scalar()?;
            let op = if name == "max" { CmpOp::Ge } else { CmpOp::Le };
            let cond = Term::cmp(op, a.clone(), b.clone());
            return Ok((
                EncodedValue::Scalar(Term::Ite(Box::new(cond), Box::new(a), Box::new(b))),
                Vec::new(),
            ));
        }
        if name == "abs" && arg_vals.len() == 1 {
            let a = arg_vals[0].clone().into_scalar()?;
            let cond = Term::cmp(CmpOp::Ge, a.clone(), Term::Int(0));
            return Ok((
                EncodedValue::Scalar(Term::Ite(
                    Box::new(cond),
                    Box::new(a.clone()),
                    Box::new(Term::Neg(Box::new(a))),
                )),
                Vec::new(),
            ));
        }
    }

    if !allow_calls {
        return Err(EncodeError::unsupported(
            "Llamadas a funciones de usuario dentro de contratos no soportadas".to_string(),
        ));
    }

    Err(EncodeError::unsupported(
        "Llamada a función desconocida o builtin no soportado",
    ))
}

fn build_option_some(inner: &EncodedValue, sorts: &BTreeMap<String, Sort>) -> EncodedValue {
    let mut leaves = BTreeMap::new();
    leaves.insert("tag".to_string(), Term::Int(1));
    let ty = match inner {
        EncodedValue::Scalar(t) => {
            leaves.insert("some".to_string(), t.clone());
            let inner_rt = ResolvedType::Scalar {
                sort: t.infer_sort(sorts),
                bounds: None,
                refinements: Vec::new(),
            };
            Some(ResolvedType::Option(Box::new(inner_rt)))
        }
        EncodedValue::Composite {
            ty,
            leaves: inner_l,
        } => {
            for (k, v) in inner_l {
                leaves.insert(join_leaf("some", k), v.clone());
            }
            ty.as_ref()
                .map(|it| ResolvedType::Option(Box::new(it.clone())))
        }
    };
    EncodedValue::Composite { ty, leaves }
}

fn build_result_ok(inner: &EncodedValue, sorts: &BTreeMap<String, Sort>) -> EncodedValue {
    let mut leaves = BTreeMap::new();
    leaves.insert("tag".to_string(), Term::Int(0));
    let ty = match inner {
        EncodedValue::Scalar(t) => {
            leaves.insert("ok".to_string(), t.clone());
            let ok_rt = ResolvedType::Scalar {
                sort: t.infer_sort(sorts),
                bounds: None,
                refinements: Vec::new(),
            };
            Some(ResolvedType::Result(
                Box::new(ok_rt),
                Box::new(ResolvedType::Unknown),
            ))
        }
        EncodedValue::Composite {
            ty,
            leaves: inner_l,
        } => {
            for (k, v) in inner_l {
                leaves.insert(join_leaf("ok", k), v.clone());
            }
            ty.as_ref().map(|ok_rt| {
                ResolvedType::Result(Box::new(ok_rt.clone()), Box::new(ResolvedType::Unknown))
            })
        }
    };
    EncodedValue::Composite { ty, leaves }
}

fn build_result_err(inner: &EncodedValue, sorts: &BTreeMap<String, Sort>) -> EncodedValue {
    let mut leaves = BTreeMap::new();
    leaves.insert("tag".to_string(), Term::Int(1));
    let ty = match inner {
        EncodedValue::Scalar(t) => {
            leaves.insert("err".to_string(), t.clone());
            let err_rt = ResolvedType::Scalar {
                sort: t.infer_sort(sorts),
                bounds: None,
                refinements: Vec::new(),
            };
            Some(ResolvedType::Result(
                Box::new(ResolvedType::Unknown),
                Box::new(err_rt),
            ))
        }
        EncodedValue::Composite {
            ty,
            leaves: inner_l,
        } => {
            for (k, v) in inner_l {
                leaves.insert(join_leaf("err", k), v.clone());
            }
            ty.as_ref().map(|err_rt| {
                ResolvedType::Result(Box::new(ResolvedType::Unknown), Box::new(err_rt.clone()))
            })
        }
    };
    EncodedValue::Composite { ty, leaves }
}

fn build_enum_variant(
    rt: ResolvedType,
    vi: usize,
    arg_vals: &[EncodedValue],
) -> Result<EncodedValue, EncodeError> {
    let ResolvedType::Enum { variants, .. } = &rt else {
        return Err(EncodeError::unsupported("Se esperaba tipo enum"));
    };
    let var = &variants[vi];
    if arg_vals.len() != var.fields.len() {
        return Err(EncodeError::unsupported(format!(
            "Aridad incorrecta en variante '{}'",
            var.name
        )));
    }
    let mut leaves = BTreeMap::new();
    leaves.insert("tag".to_string(), Term::Int(vi as i128));
    for (fi, (arg_v, fty)) in arg_vals.iter().zip(var.fields.iter()).enumerate() {
        let sub_leaves = materialize_leaves(arg_v, fty)?;
        let prefix = format!("v{vi}.{fi}");
        for (suf, t) in sub_leaves {
            leaves.insert(join_leaf(&prefix, &suf), t);
        }
    }
    Ok(EncodedValue::Composite {
        ty: Some(rt),
        leaves,
    })
}

pub fn encode_user_call_vals(
    call_expr: &HirExpr,
    target_id: NodeId,
    arg_vals: &[EncodedValue],
    ctx: &mut EncodeCtx<'_>,
) -> Result<(EncodedValue, Vec<CallSite>), EncodeError> {
    let target_node = ctx
        .module
        .get(&target_id)
        .ok_or_else(|| EncodeError::unsupported(format!("Callee '{target_id}' no encontrado")))?;
    let HirNodeKind::Function(callee_fn) = &target_node.kind else {
        return Err(EncodeError::unsupported(format!(
            "Llamada a '{target_id}' que no es una función"
        )));
    };
    if arg_vals.len() != callee_fn.params.len() {
        return Err(EncodeError::unsupported(format!(
            "Número de argumentos inválido al llamar a '{target_id}'"
        )));
    }

    let mut callee_sorts = BTreeMap::new();
    let mut callee_ctx = EncodeCtx::new(
        ctx.module,
        target_node.hot_module.as_deref(),
        ctx.enums,
        &mut callee_sorts,
    );
    callee_ctx.array_lit_counter = ctx.array_lit_counter;

    let mut callee_pre_parts = Vec::new();
    let mut subst = BTreeMap::new();

    for (param, arg_val) in callee_fn.params.iter().zip(arg_vals.iter()) {
        let p_pre = bind_param(&param.name, &param.ty, &mut callee_ctx)?;
        callee_pre_parts.push(p_pre);

        let param_rt = callee_ctx.param_types.get(&param.name).unwrap().clone();
        if param_rt.is_composite() {
            let mat = materialize_leaves(arg_val, &param_rt)?;
            for (suf, term) in mat {
                subst.insert(join_leaf(&param.name, &suf), term);
            }
        } else {
            let arg_term = arg_val.clone().into_scalar()?;
            subst.insert(param.name.clone(), arg_term);
        }
    }

    for contract in &callee_fn.contracts {
        if matches!(contract.kind, ContractKind::Requires) {
            let (t, _) = encode_expr(&contract.expr, &mut callee_ctx, false)?;
            callee_pre_parts.push(t);
        }
    }

    let pre_arr_lits: BTreeMap<String, usize> = callee_ctx.array_lit_lens.clone();
    for (arr_name, len) in &pre_arr_lits {
        callee_pre_parts.push(Term::eq(
            Term::ArrayLen(Box::new(Term::Var(arr_name.clone()))),
            Term::Int(*len as i128),
        ));
    }

    let index = ctx.call_counter;
    ctx.call_counter += 1;
    let call_var = format!("call#{index}#{}", target_id.as_str());

    let mut callee_post_parts = Vec::new();
    let ret_rt = if let Some(ret_ty) = &callee_fn.return_type {
        let rt = resolve_type_expr(ctx.module, target_node.hot_module.as_deref(), ret_ty, 0)?;
        callee_post_parts.push(register_and_constrain_type(
            "result",
            &rt,
            &mut callee_ctx,
            None,
            true,
        )?);
        if let Some(rr) = &ret_ty.refinement {
            let prev = callee_ctx.self_var.replace(Term::Var("result".to_string()));
            let lowered = lower_expr(rr);
            let enc = encode_expr(&lowered, &mut callee_ctx, false);
            callee_ctx.self_var = prev;
            callee_post_parts.push(enc?.0);
        }
        callee_ctx.result_type = Some(rt.clone());
        Some(rt)
    } else {
        None
    };

    callee_ctx.allow_result = true;
    for contract in &callee_fn.contracts {
        if matches!(contract.kind, ContractKind::Ensures) {
            let (t, _) = encode_expr(&contract.expr, &mut callee_ctx, false)?;
            callee_post_parts.push(t);
        }
    }

    for (arr_name, len) in &callee_ctx.array_lit_lens {
        if !pre_arr_lits.contains_key(arr_name) {
            callee_post_parts.push(Term::eq(
                Term::ArrayLen(Box::new(Term::Var(arr_name.clone()))),
                Term::Int(*len as i128),
            ));
        }
    }

    // Añadir dominios de enum unitarios del callee en pre/post antes de sustituir.
    for ev in &callee_ctx.enum_vars {
        let ids = callee_ctx.enums.ids_for_type(&ev.enum_name);
        if !ids.is_empty() {
            let v = Term::Var(ev.var_name.clone());
            let dom = Term::or_all(
                ids.into_iter()
                    .map(|id| Term::cmp(CmpOp::Eq, v.clone(), Term::Int(id))),
            );
            let c = match &ev.guard {
                Some(g) => Term::implies(g.clone(), dom),
                None => dom,
            };
            if ev.var_name == "result" || ev.var_name.starts_with("result.") {
                callee_post_parts.push(c);
            } else {
                callee_pre_parts.push(c);
            }
        }
    }

    ctx.array_lit_counter = callee_ctx.array_lit_counter;
    for (arr_name, len) in &callee_ctx.array_lit_lens {
        ctx.array_lit_lens.insert(arr_name.clone(), *len);
    }
    for (k, sort) in callee_ctx.sorts.iter() {
        if k.starts_with("arr#lit#") {
            ctx.sorts.insert(k.clone(), sort.clone());
        }
    }

    let pre = Term::and_all(callee_pre_parts).substitute_many(&subst);

    let ret_val = match &ret_rt {
        Some(rt) if rt.is_composite() => {
            let mut ret_leaves = BTreeMap::new();
            for leaf in rt.leaves() {
                let res_var = join_leaf("result", &leaf.suffix);
                let call_leaf = join_leaf(&call_var, &leaf.suffix);
                ctx.sorts.insert(call_leaf.clone(), leaf.sort.clone());
                if let Some(n) = leaf.tag_count {
                    ctx.tag_bounds.insert(call_leaf.clone(), n);
                }
                let t = Term::Var(call_leaf);
                subst.insert(res_var, t.clone());
                ret_leaves.insert(leaf.suffix, t);
            }
            EncodedValue::Composite {
                ty: Some(rt.clone()),
                leaves: ret_leaves,
            }
        }
        Some(rt) => {
            let sort = rt.to_sort().unwrap_or(Sort::Int);
            ctx.sorts.insert(call_var.clone(), sort);
            subst.insert("result".to_string(), Term::Var(call_var.clone()));
            EncodedValue::Scalar(Term::Var(call_var.clone()))
        }
        None => {
            ctx.sorts.insert(call_var.clone(), Sort::Bool);
            subst.insert("result".to_string(), Term::Var(call_var.clone()));
            EncodedValue::Scalar(Term::Var(call_var.clone()))
        }
    };

    let post = Term::and_all(callee_post_parts).substitute_many(&subst);

    Ok((
        ret_val,
        vec![CallSite {
            index,
            var: call_var,
            pre,
            post,
            span: call_expr.span.clone(),
            callee: target_id,
        }],
    ))
}

/// Codifica la obligación de retorno (cotas y refinamientos) sobre `result` / `result.*`.
pub fn encode_return_contract(
    func: &HirFunction,
    ctx: &mut EncodeCtx<'_>,
) -> Result<(Option<String>, Term), EncodeError> {
    let Some(ret_ty) = &func.return_type else {
        return Ok((None, Term::Bool(true)));
    };
    let rt = resolve_type_expr(ctx.module, ctx.caller_mod, ret_ty, 0)?;
    let mut parts = vec![register_and_constrain_type(
        "result", &rt, ctx, None, false,
    )?];
    if let Some(rr) = &ret_ty.refinement {
        if rt.is_composite() {
            return Err(EncodeError::unsupported(format!(
                "Refinamiento directo en tipo de retorno compuesto '{}' no soportado",
                ret_ty.name
            )));
        }
        let prev = ctx.self_var.replace(Term::Var("result".to_string()));
        let lowered = lower_expr(rr);
        let enc = encode_expr(&lowered, ctx, false);
        ctx.self_var = prev;
        parts.push(enc?.0);
    }
    ctx.result_type = Some(rt);
    Ok((Some(ret_ty.name.clone()), Term::and_all(parts)))
}
