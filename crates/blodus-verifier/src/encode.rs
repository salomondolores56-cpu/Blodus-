//! Codificación de tipos, expresiones y llamadas HIR a términos lógicos (`Term`).

use std::collections::BTreeMap;

use blodus_ast::{BaseType, BinaryOp, ContractKind, Span, TypeExpr, UnaryOp};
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
    Struct {
        fields: Vec<ResolvedField>,
    },
}

impl ResolvedType {
    pub fn scalar_sort(&self) -> Option<&Sort> {
        match self {
            Self::Scalar { sort, .. } => Some(sort),
            Self::Struct { .. } => None,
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
    /// Tipo resuelto de parámetros declarados (escalares o structs).
    pub param_types: BTreeMap<String, ResolvedType>,
    /// Sorts de variables locales introducidas con `let`.
    pub local_sorts: BTreeMap<String, Sort>,
    pub allow_result: bool,
    pub self_var: Option<Term>,
    pub call_counter: usize,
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
            allow_result: false,
            self_var: None,
            call_counter: 0,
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
            return ty.scalar_sort().cloned();
        }
        None
    }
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
        _ => {}
    }

    if let Some(node) = lookup_type_node(module, caller_mod, name) {
        if let HirNodeKind::Type(t) = &node.kind {
            match &t.base_type {
                BaseType::Named(base_name) => {
                    let mut base =
                        resolve_type(module, node.hot_module.as_deref(), base_name, depth + 1)?;
                    if let Some(ref_expr) = &t.refinement {
                        match &mut base {
                            ResolvedType::Scalar { refinements, .. } => {
                                refinements.push(ref_expr.clone());
                            }
                            ResolvedType::Struct { .. } => {
                                return Err(EncodeError::unsupported(format!(
                                    "Refinamiento directo sobre struct '{name}' no soportado"
                                )));
                            }
                        }
                    }
                    return Ok(base);
                }
                BaseType::Struct(fields) => {
                    let mut resolved_fields = Vec::with_capacity(fields.len());
                    for field in fields {
                        let mut fty = resolve_type(
                            module,
                            node.hot_module.as_deref(),
                            &field.ty.name,
                            depth + 1,
                        )?;
                        if matches!(fty, ResolvedType::Struct { .. }) {
                            return Err(EncodeError::unsupported(format!(
                                "Struct anidado en campo '{}' de '{name}' no soportado",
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
                    return Ok(ResolvedType::Struct {
                        fields: resolved_fields,
                    });
                }
            }
        }
    }

    // Tipo no declarado ni primitivo: tratar como enum simbólico (p.ej. `Accion`).
    Ok(ResolvedType::Scalar {
        sort: Sort::Enum(name.to_string()),
        bounds: None,
        refinements: Vec::new(),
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
            if matches!(node.kind, HirNodeKind::Type(_)) {
                return Some(node);
            }
        }
    }
    let top = NodeId::new(name);
    module
        .get(&top)
        .filter(|n| matches!(n.kind, HirNodeKind::Type(_)))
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

/// Registra un parámetro (escalar o struct) en `sorts` y `param_types`, y devuelve sus asunciones.
pub fn bind_param(name: &str, ty: &TypeExpr, ctx: &mut EncodeCtx<'_>) -> Result<Term, EncodeError> {
    let resolved = resolve_type(ctx.module, ctx.caller_mod, &ty.name, 0)?;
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

/// Recorre el cuerpo hacia adelante para registrar los `Sort` de las variables locales `let`.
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
                    let rt = resolve_type(ctx.module, ctx.caller_mod, &t.name, 0)?;
                    rt.scalar_sort().cloned().ok_or_else(|| {
                        EncodeError::unsupported(format!(
                            "Variable local '{name}' de tipo struct no soportada"
                        ))
                    })?
                } else {
                    infer_hir_expr_sort(value, ctx)?
                };

                if let Some(existing) = ctx.local_sorts.get(name) {
                    if existing != &sort {
                        return Err(EncodeError::unsupported(format!(
                            "La variable local '{name}' se redeclara con otro sort"
                        )));
                    }
                } else {
                    ctx.local_sorts.insert(name.clone(), sort.clone());
                    ctx.sorts.insert(name.clone(), sort);
                }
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
            HirStmtKind::ParallelFor { .. } => {
                return Err(EncodeError::unsupported(
                    "Sentencia 'parallel for' aún no soportada por el verificador WP".to_string(),
                ));
            }
            HirStmtKind::Assign { .. } | HirStmtKind::Return(_) | HirStmtKind::Expr(_) => {}
        }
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
            if let HirExprKind::Ident(name) = &callee.kind {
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
            }
            if let Some(target_id) = resolve_callee(ctx.module, ctx.caller_mod, callee) {
                if let Some(node) = ctx.module.get(&target_id) {
                    if let HirNodeKind::Function(f) = &node.kind {
                        if let Some(ret) = &f.return_type {
                            let rt =
                                resolve_type(ctx.module, node.hot_module.as_deref(), &ret.name, 0)?;
                            return rt.scalar_sort().cloned().ok_or_else(|| {
                                EncodeError::unsupported("Retorno struct no soportado")
                            });
                        }
                    }
                }
            }
            Ok(Sort::Int)
        }
        HirExprKind::Quantifier { .. } => Err(EncodeError::unsupported(
            "Cuantificadores 'forall'/'exists' aún no soportados".to_string(),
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
            let (rt, rcalls) = encode_expr(right, ctx, allow_calls)?;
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
        HirExprKind::Quantifier { .. } => Err(EncodeError::unsupported(
            "Cuantificadores 'forall'/'exists' aún no soportados por el verificador".to_string(),
        )),
    }
}

fn encode_call(
    call_expr: &HirExpr,
    callee: &HirExpr,
    args: &[HirExpr],
    ctx: &mut EncodeCtx<'_>,
    allow_calls: bool,
) -> Result<(Term, Vec<CallSite>), EncodeError> {
    if let HirExprKind::Ident(name) = &callee.kind {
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

    let target_id = resolve_callee(ctx.module, ctx.caller_mod, callee).ok_or_else(|| {
        EncodeError::unsupported("Llamada a función desconocida o builtin no soportado")
    })?;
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
        let rt = resolve_type(
            ctx.module,
            target_node.hot_module.as_deref(),
            &ret_ty.name,
            0,
        )?;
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
    let rt = resolve_type(ctx.module, ctx.caller_mod, &ret_ty.name, 0)?;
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
        ResolvedType::Struct { .. } => Err(EncodeError::unsupported(format!(
            "Tipo de retorno struct '{}' no soportado",
            ret_ty.name
        ))),
    }
}
