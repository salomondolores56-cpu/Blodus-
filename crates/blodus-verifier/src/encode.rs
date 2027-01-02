//! Codificación de tipos, expresiones y llamadas HIR a términos lógicos (`Term`).

use std::collections::BTreeMap;

use blodus_ast::{BaseType, BinaryOp, ContractKind, QuantifierKind, Span, TypeExpr, UnaryOp};
use blodus_hir::{
    lower_expr, resolve_callee, HirBlock, HirExpr, HirExprKind, HirFunction, HirModule, HirNode,
    HirNodeKind, HirStmtKind, NodeId,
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

/// Tabla compartida de constantes `enum` (p.ej. `Accion::Aislar -> 0`).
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

/// Campo ya resuelto de un `struct`.
#[derive(Clone, Debug)]
pub struct ResolvedField {
    pub name: String,
    pub ty: ResolvedType,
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
        fields: Vec<ResolvedField>,
    },
}

impl ResolvedType {
    pub fn scalar_sort(&self) -> Option<&Sort> {
        match self {
            Self::Scalar { sort, .. } => Some(sort),
            Self::Array { .. } | Self::Struct { .. } => None,
        }
    }

    pub fn to_sort(&self) -> Option<Sort> {
        match self {
            Self::Scalar { sort, .. } => Some(sort.clone()),
            Self::Array { elem_sort, .. } => Some(Sort::Array(Box::new(elem_sort.clone()))),
            Self::Struct { .. } => None,
        }
    }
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

/// Contexto mutable de codificación para una función.
pub struct EncodeCtx<'a> {
    pub module: &'a HirModule,
    pub caller_mod: Option<&'a str>,
    pub enums: &'a mut EnumTable,
    pub sorts: &'a mut BTreeMap<String, Sort>,
    /// Tipo resuelto de parámetros declarados (escalares, arrays o structs).
    pub param_types: BTreeMap<String, ResolvedType>,
    /// Sorts de variables locales introducidas con `let` o `for`.
    pub local_sorts: BTreeMap<String, Sort>,
    /// Tipos resueltos de variables locales con anotación explícita.
    pub local_types: BTreeMap<String, ResolvedType>,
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

/// Resuelve una `TypeExpr` (incluyendo slices `[T]`).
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
            ResolvedType::Array { .. } | ResolvedType::Struct { .. } => {
                return Err(EncodeError::unsupported(format!(
                    "Tipo de elemento '{}' en slice no soportado por el verificador",
                    elem.name
                )));
            }
        }
    }
    resolve_type(module, caller_mod, &ty.name, depth)
}

/// Resuelve un nombre de tipo (`u8`, `f32`, `Porcentaje`, `Paquete`, `Accion`, etc.).
///
/// Nota: los flotantes `f32`/`f64` se modelan como reales matemáticos (`Sort::Real`),
/// sin redondeo IEEE-754 ni `NaN`.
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
        "i8" => {
            return Ok(int_type(Some(i8::MIN as i128), Some(i8::MAX as i128)));
        }
        "i16" => {
            return Ok(int_type(Some(i16::MIN as i128), Some(i16::MAX as i128)));
        }
        "i32" => {
            return Ok(int_type(Some(i32::MIN as i128), Some(i32::MAX as i128)));
        }
        "i64" | "isize" => {
            return Ok(int_type(Some(i64::MIN as i128), Some(i64::MAX as i128)));
        }
        "i128" => {
            return Ok(int_type(None, None));
        }
        "u8" => {
            return Ok(int_type(Some(0), Some(u8::MAX as i128)));
        }
        "u16" => {
            return Ok(int_type(Some(0), Some(u16::MAX as i128)));
        }
        "u32" => {
            return Ok(int_type(Some(0), Some(u32::MAX as i128)));
        }
        "u64" | "usize" => {
            return Ok(int_type(Some(0), Some(u64::MAX as i128)));
        }
        "u128" => {
            return Ok(int_type(Some(0), None));
        }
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
                            ResolvedType::Array { .. } | ResolvedType::Struct { .. } => {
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
                if e.variants.iter().any(|v| !v.fields.is_empty()) {
                    return Err(EncodeError::unsupported(format!(
                        "Enum con payload '{name}' aún no soportado por el verificador"
                    )));
                }
                return Ok(ResolvedType::Scalar {
                    sort: Sort::Enum(name.to_string()),
                    bounds: None,
                    refinements: Vec::new(),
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
        if matches!(
            fty,
            ResolvedType::Struct { .. } | ResolvedType::Array { .. }
        ) {
            return Err(EncodeError::unsupported(format!(
                "Campo compuesto '{}' en struct '{name}' no soportado",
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

fn lookup_type_node<'a>(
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

/// Registra un parámetro (escalar, array o struct) en `sorts` y `param_types`, y devuelve sus asunciones.
pub fn bind_param(name: &str, ty: &TypeExpr, ctx: &mut EncodeCtx<'_>) -> Result<Term, EncodeError> {
    let resolved = resolve_type_expr(ctx.module, ctx.caller_mod, ty, 0)?;
    let mut assumptions = Vec::new();

    match &resolved {
        ResolvedType::Scalar {
            sort,
            bounds,
            refinements,
        } => {
            ctx.sorts.insert(name.to_string(), sort.clone());
            let v = Term::Var(name.to_string());
            assumptions.push(bounds_term(&v, *bounds));
            for r in refinements {
                let prev = ctx.self_var.replace(v.clone());
                let encoded = encode_expr(r, ctx, false);
                ctx.self_var = prev;
                assumptions.push(encoded?.0);
            }
        }
        ResolvedType::Array {
            elem_sort,
            elem_bounds,
            elem_refinements,
        } => {
            ctx.sorts
                .insert(name.to_string(), Sort::Array(Box::new(elem_sort.clone())));
            let v = Term::Var(name.to_string());
            assumptions.push(Term::and(
                Term::cmp(CmpOp::Ge, Term::ArrayLen(Box::new(v.clone())), Term::Int(0)),
                Term::cmp(
                    CmpOp::Le,
                    Term::ArrayLen(Box::new(v.clone())),
                    Term::Int(i64::MAX as i128),
                ),
            ));
            if elem_bounds.is_some() || !elem_refinements.is_empty() {
                let k_name = format!("__elem#{name}");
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
                assumptions.push(Term::Quantifier {
                    kind: QuantifierKind::ForAll,
                    var: k_name,
                    start: Box::new(Term::Int(0)),
                    end: Box::new(Term::ArrayLen(Box::new(v))),
                    body: Box::new(Term::and_all(body_parts)),
                });
            }
        }
        ResolvedType::Struct { fields } => {
            for field in fields {
                if let ResolvedType::Scalar {
                    sort,
                    bounds,
                    refinements,
                } = &field.ty
                {
                    let var_name = format!("{name}.{}", field.name);
                    ctx.sorts.insert(var_name.clone(), sort.clone());
                    let v = Term::Var(var_name);
                    assumptions.push(bounds_term(&v, *bounds));
                    for r in refinements {
                        let prev = ctx.self_var.replace(v.clone());
                        let encoded = encode_expr(r, ctx, false);
                        ctx.self_var = prev;
                        assumptions.push(encoded?.0);
                    }
                }
            }
        }
    }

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

/// Recorre el cuerpo hacia adelante para registrar los `Sort` de las variables locales `let` y `for`.
pub fn collect_local_sorts(block: &HirBlock, ctx: &mut EncodeCtx<'_>) -> Result<(), EncodeError> {
    for stmt in &block.stmts {
        match &stmt.kind {
            HirStmtKind::Let {
                name, ty, value, ..
            } => {
                let sort = if let Some(t) = ty {
                    if t.refinement.is_some() {
                        return Err(EncodeError::unsupported(format!(
                            "Refinamiento en variable local '{name}' no soportado"
                        )));
                    }
                    let rt = resolve_type_expr(ctx.module, ctx.caller_mod, t, 0)?;
                    let s = rt.to_sort().ok_or_else(|| {
                        EncodeError::unsupported(format!(
                            "Variable local '{name}' de tipo struct no soportada"
                        ))
                    })?;
                    ctx.local_types.insert(name.clone(), rt);
                    s
                } else {
                    infer_hir_expr_sort(value, ctx)?
                };

                register_local_sort(name, sort, ctx)?;
            }
            HirStmtKind::If {
                then_branch,
                else_branch,
                ..
            } => {
                collect_local_sorts(then_branch, ctx)?;
                if let Some(els) = else_branch {
                    collect_local_sorts(els, ctx)?;
                }
            }
            HirStmtKind::While { body, .. } => {
                collect_local_sorts(body, ctx)?;
            }
            HirStmtKind::For { binding, body, .. } => {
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
            HirStmtKind::Assign { .. } | HirStmtKind::Return(_) | HirStmtKind::Expr(_) => {}
        }
    }
    Ok(())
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

fn infer_hir_expr_sort(expr: &HirExpr, ctx: &EncodeCtx<'_>) -> Result<Sort, EncodeError> {
    match &expr.kind {
        HirExprKind::IntLit(_) => Ok(Sort::Int),
        HirExprKind::FloatLit(_) => Ok(Sort::Real),
        HirExprKind::BoolLit(_) => Ok(Sort::Bool),
        HirExprKind::StringLit(_) => Err(EncodeError::unsupported(
            "Literales de cadena no soportados".to_string(),
        )),
        HirExprKind::Ident(name) => Ok(ctx.lookup_var_sort(name).unwrap_or(Sort::Int)),
        HirExprKind::Path(segs) => {
            if let Some(first) = segs.first() {
                Ok(Sort::Enum(first.clone()))
            } else {
                Ok(Sort::Int)
            }
        }
        HirExprKind::FieldAccess { object, field } => {
            if let HirExprKind::Ident(p) = &object.kind {
                let key = format!("{p}.{field}");
                Ok(ctx.sorts.get(&key).cloned().unwrap_or(Sort::Int))
            } else {
                Err(EncodeError::unsupported(
                    "Acceso a campo anidado no soportado".to_string(),
                ))
            }
        }
        HirExprKind::Unary { op, expr } => match op {
            UnaryOp::Not => Ok(Sort::Bool),
            UnaryOp::Neg => infer_hir_expr_sort(expr, ctx),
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
            | BinaryOp::Ge => Ok(Sort::Bool),
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Mod => {
                let ls = infer_hir_expr_sort(left, ctx)?;
                let rs = infer_hir_expr_sort(right, ctx)?;
                if matches!(ls, Sort::Real) || matches!(rs, Sort::Real) {
                    Ok(Sort::Real)
                } else {
                    Ok(Sort::Int)
                }
            }
        },
        HirExprKind::Call { callee, args } => {
            if let Some(target_id) = resolve_callee(ctx.module, ctx.caller_mod, callee) {
                if let Some(node) = ctx.module.get(&target_id) {
                    if let HirNodeKind::Function(f) = &node.kind {
                        if let Some(ret) = &f.return_type {
                            let rt =
                                resolve_type_expr(ctx.module, node.hot_module.as_deref(), ret, 0)?;
                            return rt.to_sort().ok_or_else(|| {
                                EncodeError::unsupported("Retorno struct no soportado")
                            });
                        }
                    }
                }
            }
            if let HirExprKind::Ident(name) = &callee.kind {
                if name == "len" && args.len() == 1 {
                    return Ok(Sort::Int);
                }
                if name == "max" || name == "min" {
                    let mut out = Sort::Int;
                    for a in args {
                        if matches!(infer_hir_expr_sort(a, ctx)?, Sort::Real) {
                            out = Sort::Real;
                        }
                    }
                    return Ok(out);
                }
                if name == "abs" {
                    return if let Some(a) = args.first() {
                        infer_hir_expr_sort(a, ctx)
                    } else {
                        Ok(Sort::Int)
                    };
                }
                if matches!(
                    name.as_str(),
                    "arena_alloc_array" | "arena_clone_str" | "arena_concat_str"
                ) {
                    return Err(EncodeError::unsupported(format!(
                        "Builtin de arena '{name}' aún no soportado por el verificador"
                    )));
                }
            }
            Ok(Sort::Int)
        }
        HirExprKind::ArrayLit(elems) => {
            let elem_sort = if let Some(first) = elems.first() {
                infer_hir_expr_sort(first, ctx)?
            } else {
                Sort::Int
            };
            Ok(Sort::Array(Box::new(elem_sort)))
        }
        HirExprKind::Index { object, .. } => match infer_hir_expr_sort(object, ctx)? {
            Sort::Array(elem) => Ok(*elem),
            _ => Ok(Sort::Int),
        },
        HirExprKind::Quantifier { .. } => Ok(Sort::Bool),
        HirExprKind::StructLit { .. } => Err(EncodeError::unsupported(
            "Literales 'struct' aún no soportados por el verificador".to_string(),
        )),
        HirExprKind::Match { .. } => Err(EncodeError::unsupported(
            "Expresión 'match' aún no soportada por el verificador".to_string(),
        )),
        HirExprKind::Try { .. } => Err(EncodeError::unsupported(
            "Operador '?' aún no soportado por el verificador".to_string(),
        )),
        HirExprKind::Range { .. } => Err(EncodeError::unsupported(
            "Rango 'start..end' solo válido dentro de 'for' o cuantificadores".to_string(),
        )),
    }
}

/// Codifica una expresión HIR en un `Term` y la lista de llamadas a funciones de usuario encontradas.
pub fn encode_expr(
    expr: &HirExpr,
    ctx: &mut EncodeCtx<'_>,
    allow_calls: bool,
) -> Result<(Term, Vec<CallSite>), EncodeError> {
    match &expr.kind {
        HirExprKind::IntLit(v) => Ok((Term::Int(*v as i128), Vec::new())),
        HirExprKind::FloatLit(v) => {
            let r = Rational::from_f64_literal(*v).ok_or_else(|| {
                EncodeError::unsupported(format!("Literal flotante no representable: {v}"))
            })?;
            Ok((Term::Real(r), Vec::new()))
        }
        HirExprKind::BoolLit(b) => Ok((Term::Bool(*b), Vec::new())),
        HirExprKind::StringLit(_) => Err(EncodeError::unsupported(
            "Literales de cadena no soportados por el verificador".to_string(),
        )),
        HirExprKind::Ident(name) => {
            if name == "self" {
                let t = ctx.self_var.clone().ok_or_else(|| {
                    EncodeError::unsupported("'self' solo es válido dentro de un refinamiento")
                })?;
                return Ok((t, Vec::new()));
            }
            if name == "result" && !ctx.allow_result {
                return Err(EncodeError::unsupported(
                    "'result' solo es válido dentro de postcondiciones 'ensures'",
                ));
            }
            Ok((Term::Var(name.clone()), Vec::new()))
        }
        HirExprKind::FieldAccess { object, field } => {
            if let HirExprKind::Ident(base) = &object.kind {
                Ok((Term::Var(format!("{base}.{field}")), Vec::new()))
            } else {
                Err(EncodeError::unsupported(
                    "Acceso a campo anidado no soportado por el verificador".to_string(),
                ))
            }
        }
        HirExprKind::Path(segs) => {
            let key = segs.join("::");
            let id = ctx.enums.register(&key);
            Ok((Term::Int(id), Vec::new()))
        }
        HirExprKind::Unary { op, expr: inner } => {
            let (t, calls) = encode_expr(inner, ctx, allow_calls)?;
            let out = match op {
                UnaryOp::Not => !t,
                UnaryOp::Neg => Term::Neg(Box::new(t)),
            };
            Ok((out, calls))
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
            Ok((term, calls))
        }
        HirExprKind::Call { callee, args } => encode_call(expr, callee, args, ctx, allow_calls),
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
            Ok((acc, calls))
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
            Ok((Term::Select(Box::new(arr_t), Box::new(idx_t)), calls))
        }
        HirExprKind::Range { .. } => Err(EncodeError::unsupported(
            "Expresión de rango 'start..end' solo válida en 'for' o cuantificadores".to_string(),
        )),
        HirExprKind::StructLit { .. } => Err(EncodeError::unsupported(
            "Literales 'struct' aún no soportados por el verificador".to_string(),
        )),
        HirExprKind::Match { .. } => Err(EncodeError::unsupported(
            "Expresión 'match' aún no soportada por el verificador".to_string(),
        )),
        HirExprKind::Try { .. } => Err(EncodeError::unsupported(
            "Operador '?' aún no soportado por el verificador".to_string(),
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
                Term::Quantifier {
                    kind: *kind,
                    var: binding.clone(),
                    start: Box::new(start_t),
                    end: Box::new(end_t),
                    body: Box::new(body_t),
                },
                calls,
            ))
        }
    }
}

fn encode_call(
    call_expr: &HirExpr,
    callee: &HirExpr,
    args: &[HirExpr],
    ctx: &mut EncodeCtx<'_>,
    allow_calls: bool,
) -> Result<(Term, Vec<CallSite>), EncodeError> {
    if let Some(target_id) = resolve_callee(ctx.module, ctx.caller_mod, callee) {
        if !allow_calls {
            return Err(EncodeError::unsupported(
                "Llamadas a funciones de usuario dentro de contratos no soportadas".to_string(),
            ));
        }
        return encode_user_call(call_expr, target_id, args, ctx);
    }

    if let HirExprKind::Ident(name) = &callee.kind {
        if name == "len" && args.len() == 1 {
            let (arr_t, calls) = encode_expr(&args[0], ctx, allow_calls)?;
            return Ok((Term::ArrayLen(Box::new(arr_t)), calls));
        }
        if (name == "max" || name == "min") && args.len() == 2 {
            let (a, mut calls) = encode_expr(&args[0], ctx, allow_calls)?;
            let (b, bcalls) = encode_expr(&args[1], ctx, allow_calls)?;
            calls.extend(bcalls);
            let op = if name == "max" { CmpOp::Ge } else { CmpOp::Le };
            let cond = Term::cmp(op, a.clone(), b.clone());
            return Ok((Term::Ite(Box::new(cond), Box::new(a), Box::new(b)), calls));
        }
        if name == "abs" && args.len() == 1 {
            let (a, calls) = encode_expr(&args[0], ctx, allow_calls)?;
            let cond = Term::cmp(CmpOp::Ge, a.clone(), Term::Int(0));
            return Ok((
                Term::Ite(
                    Box::new(cond),
                    Box::new(a.clone()),
                    Box::new(Term::Neg(Box::new(a))),
                ),
                calls,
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

fn encode_user_call(
    call_expr: &HirExpr,
    target_id: NodeId,
    args: &[HirExpr],
    ctx: &mut EncodeCtx<'_>,
) -> Result<(Term, Vec<CallSite>), EncodeError> {
    let target_node = ctx
        .module
        .get(&target_id)
        .ok_or_else(|| EncodeError::unsupported(format!("Callee '{target_id}' no encontrado")))?;
    let HirNodeKind::Function(callee_fn) = &target_node.kind else {
        return Err(EncodeError::unsupported(format!(
            "Llamada a '{target_id}' que no es una función"
        )));
    };
    if args.len() != callee_fn.params.len() {
        return Err(EncodeError::unsupported(format!(
            "Número de argumentos inválido al llamar a '{target_id}'"
        )));
    }

    let mut all_calls = Vec::new();
    let mut arg_terms = Vec::with_capacity(args.len());
    for arg in args {
        let (t, c) = encode_expr(arg, ctx, true)?;
        all_calls.extend(c);
        arg_terms.push(t);
    }

    // Construir mapa de sustitución simultánea y contexto del callee.
    let mut callee_sorts = BTreeMap::new();
    let mut callee_ctx = EncodeCtx::new(
        ctx.module,
        target_node.hot_module.as_deref(),
        ctx.enums,
        &mut callee_sorts,
    );

    let mut callee_pre_parts = Vec::new();
    let mut subst = BTreeMap::new();

    for (param, (arg_hir, arg_term)) in callee_fn.params.iter().zip(args.iter().zip(arg_terms)) {
        let p_pre = bind_param(&param.name, &param.ty, &mut callee_ctx)?;
        callee_pre_parts.push(p_pre);

        match callee_ctx.param_types.get(&param.name) {
            Some(ResolvedType::Struct { fields }) => {
                let HirExprKind::Ident(arg_name) = &arg_hir.kind else {
                    return Err(EncodeError::unsupported(format!(
                        "Argumento struct para '{}' en llamada a '{target_id}' debe ser un identificador",
                        param.name
                    )));
                };
                if !matches!(
                    ctx.param_types.get(arg_name),
                    Some(ResolvedType::Struct { .. })
                ) {
                    return Err(EncodeError::unsupported(format!(
                        "El argumento '{arg_name}' no es un struct compatible con '{}'",
                        param.name
                    )));
                }
                for f in fields {
                    subst.insert(
                        format!("{}.{}", param.name, f.name),
                        Term::Var(format!("{arg_name}.{}", f.name)),
                    );
                }
            }
            _ => {
                subst.insert(param.name.clone(), arg_term);
            }
        }
    }

    for contract in &callee_fn.contracts {
        if matches!(contract.kind, ContractKind::Requires) {
            let (t, _) = encode_expr(&contract.expr, &mut callee_ctx, false)?;
            callee_pre_parts.push(t);
        }
    }

    let index = ctx.call_counter;
    ctx.call_counter += 1;
    let call_var = format!("call#{index}#{}", target_id.as_str());

    let mut callee_post_parts = Vec::new();
    let ret_sort = if let Some(ret_ty) = &callee_fn.return_type {
        let rt = resolve_type_expr(ctx.module, target_node.hot_module.as_deref(), ret_ty, 0)?;
        match rt {
            ResolvedType::Scalar {
                sort,
                bounds,
                refinements,
            } => {
                callee_ctx.sorts.insert("result".to_string(), sort.clone());
                let res_v = Term::Var("result".to_string());
                callee_post_parts.push(bounds_term(&res_v, bounds));
                for r in refinements {
                    let prev = callee_ctx.self_var.replace(res_v.clone());
                    let enc = encode_expr(&r, &mut callee_ctx, false);
                    callee_ctx.self_var = prev;
                    callee_post_parts.push(enc?.0);
                }
                if let Some(rr) = &ret_ty.refinement {
                    let prev = callee_ctx.self_var.replace(res_v.clone());
                    let lowered = lower_expr(rr);
                    let enc = encode_expr(&lowered, &mut callee_ctx, false);
                    callee_ctx.self_var = prev;
                    callee_post_parts.push(enc?.0);
                }
                sort
            }
            ResolvedType::Array { elem_sort, .. } => {
                let s = Sort::Array(Box::new(elem_sort));
                callee_ctx.sorts.insert("result".to_string(), s.clone());
                callee_post_parts.push(Term::and(
                    Term::cmp(
                        CmpOp::Ge,
                        Term::ArrayLen(Box::new(Term::Var("result".to_string()))),
                        Term::Int(0),
                    ),
                    Term::cmp(
                        CmpOp::Le,
                        Term::ArrayLen(Box::new(Term::Var("result".to_string()))),
                        Term::Int(i64::MAX as i128),
                    ),
                ));
                s
            }
            ResolvedType::Struct { .. } => {
                return Err(EncodeError::unsupported(format!(
                    "Tipo de retorno struct en '{target_id}' no soportado"
                )));
            }
        }
    } else {
        Sort::Bool
    };

    callee_ctx.allow_result = true;
    for contract in &callee_fn.contracts {
        if matches!(contract.kind, ContractKind::Ensures) {
            let (t, _) = encode_expr(&contract.expr, &mut callee_ctx, false)?;
            callee_post_parts.push(t);
        }
    }

    let pre = Term::and_all(callee_pre_parts).substitute_many(&subst);
    subst.insert("result".to_string(), Term::Var(call_var.clone()));
    let post = Term::and_all(callee_post_parts).substitute_many(&subst);

    ctx.sorts.insert(call_var.clone(), ret_sort);

    all_calls.push(CallSite {
        index,
        var: call_var.clone(),
        pre,
        post,
        span: call_expr.span.clone(),
        callee: target_id,
    });

    Ok((Term::Var(call_var), all_calls))
}

/// Codifica la obligación de retorno (cotas y refinamientos) sobre `Var("result")`.
pub fn encode_return_contract(
    func: &HirFunction,
    ctx: &mut EncodeCtx<'_>,
) -> Result<(Option<String>, Term), EncodeError> {
    let Some(ret_ty) = &func.return_type else {
        return Ok((None, Term::Bool(true)));
    };
    let rt = resolve_type_expr(ctx.module, ctx.caller_mod, ret_ty, 0)?;
    match rt {
        ResolvedType::Scalar {
            sort,
            bounds,
            refinements,
        } => {
            ctx.sorts.insert("result".to_string(), sort);
            let res_v = Term::Var("result".to_string());
            let mut parts = vec![bounds_term(&res_v, bounds)];
            for r in refinements {
                let prev = ctx.self_var.replace(res_v.clone());
                let enc = encode_expr(&r, ctx, false);
                ctx.self_var = prev;
                parts.push(enc?.0);
            }
            if let Some(rr) = &ret_ty.refinement {
                let prev = ctx.self_var.replace(res_v.clone());
                let lowered = lower_expr(rr);
                let enc = encode_expr(&lowered, ctx, false);
                ctx.self_var = prev;
                parts.push(enc?.0);
            }
            Ok((Some(ret_ty.name.clone()), Term::and_all(parts)))
        }
        ResolvedType::Array { elem_sort, .. } => {
            ctx.sorts
                .insert("result".to_string(), Sort::Array(Box::new(elem_sort)));
            Ok((
                Some(ret_ty.name.clone()),
                Term::and(
                    Term::cmp(
                        CmpOp::Ge,
                        Term::ArrayLen(Box::new(Term::Var("result".to_string()))),
                        Term::Int(0),
                    ),
                    Term::cmp(
                        CmpOp::Le,
                        Term::ArrayLen(Box::new(Term::Var("result".to_string()))),
                        Term::Int(i64::MAX as i128),
                    ),
                ),
            ))
        }
        ResolvedType::Struct { .. } => Err(EncodeError::unsupported(format!(
            "Tipo de retorno struct '{}' no soportado",
            ret_ty.name
        ))),
    }
}
