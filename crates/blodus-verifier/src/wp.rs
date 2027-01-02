//! Cálculo de Precondición Más Débil (`wp`) con soporte de bucles `while`/`for`, arrays,
//! `struct`, `enum`, `match`, `Option`, `Result`, `?` y `BoundsSite`.

use std::collections::{BTreeMap, BTreeSet};

use blodus_ast::{BinaryOp, PatternBindingKind, PatternKind, Span, UnaryOp};
use blodus_hir::{
    resolve_callee, HirBlock, HirExpr, HirExprKind, HirMatchArmBody, HirNodeKind, HirStmt,
    HirStmtKind,
};

use crate::encode::{
    decode_match_pattern, default_term_for_sort, encode_call_vals, encode_expr_val,
    extract_field_value, extract_payload_prefix, infer_hir_expr_resolved_type,
    is_disjoint_from_all, join_leaf, materialize_leaves, resolve_struct_from_path,
    resolve_type_expr, BoundsSite, CallSite, EncodeCtx, EncodeError, EncodedValue, ResolvedType,
};
use crate::term::{ArithOp, CmpOp, Sort, Term};

/// Modo de manejo de las pre/postcondiciones de llamadas a funciones de usuario.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallMode {
    /// Asume `(pre ∧ post) ⇒ Q` en todas las llamadas (para `ensures`, `E4005`, `E4008`).
    AssumeAll,
    /// Aserta `pre ∧ (post ⇒ Q)` únicamente en la llamada `index` (`E4006`).
    AssertOnly(usize),
}

/// Modo de manejo de comprobaciones de límites de array (`arr[idx]`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BoundsMode {
    /// Ignora los sitios de límites (usado para obligaciones no-bounds).
    Ignore,
    /// Aserta únicamente el sitio de límites con `index` dado (`bounds_check`).
    AssertOnly(usize),
}

/// Obligación individual de un bucle (`while` o `for`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LoopObKind {
    InvariantInitiation(usize),
    InvariantPreservation(usize),
    ImplicitInvariantPreservation,
    TerminationNonNegative,
    TerminationDecrease,
}

/// Objetivo actual de una pasada de cálculo WP.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WpTarget {
    Main,
    LoopObligation { loop_id: usize, kind: LoopObKind },
}

/// Metadatos de un bucle descubierto durante la pasada principal de WP.
#[derive(Clone, Debug)]
pub struct LoopSite {
    pub index: usize,
    pub span: Span,
    pub invariant_spans: Vec<Span>,
    pub for_impl_span: Option<Span>,
    pub decreases_span: Option<Span>,
}

/// Construye la fórmula `guard ==> (0 <= idx && idx < len)` para un `BoundsSite`.
pub fn bounds_check_term(site: &BoundsSite) -> Term {
    let in_bounds = Term::and(
        Term::cmp(CmpOp::Ge, site.idx.clone(), Term::Int(0)),
        Term::cmp(CmpOp::Lt, site.idx.clone(), site.len.clone()),
    );
    Term::implies(site.guard.clone(), in_bounds)
}

/// Codifica una expresión escalar y drena los `BoundsSite`s registrados por ella.
pub fn encode_expr_with_bounds(
    expr: &HirExpr,
    ectx: &mut EncodeCtx<'_>,
    allow_calls: bool,
) -> Result<(Term, Vec<CallSite>, Vec<BoundsSite>), EncodeError> {
    let (val, calls, bounds) = encode_expr_val_with_bounds(expr, ectx, allow_calls)?;
    Ok((val.into_scalar()?, calls, bounds))
}

/// Codifica una expresión (`EncodedValue`) y drena los `BoundsSite`s registrados por ella.
pub fn encode_expr_val_with_bounds(
    expr: &HirExpr,
    ectx: &mut EncodeCtx<'_>,
    allow_calls: bool,
) -> Result<(EncodedValue, Vec<CallSite>, Vec<BoundsSite>), EncodeError> {
    let mark = ectx.recorded_bounds.len();
    let (val, calls) = encode_expr_val(expr, ectx, allow_calls)?;
    let bounds = ectx
        .recorded_bounds
        .drain(mark..)
        .map(|p| p.into_bounds_site())
        .collect();
    Ok((val, calls, bounds))
}

/// Contexto del cálculo WP para una obligación dada.
pub struct WpCtx {
    /// Fórmula de postcondición aplicada en sentencias `return` (puede referenciar `result` / `result.*`).
    pub q_ret: Term,
    pub mode: CallMode,
    pub bounds_mode: BoundsMode,
    pub target: WpTarget,
    pub loop_counter: usize,
    pub havoc_counter: usize,
    pub match_temp_counter: usize,
    /// Registro de todas las llamadas encontradas en orden determinista de recorrido.
    pub discovered_calls: Vec<CallSite>,
    /// Registro de todos los accesos `arr[idx]` descubiertos.
    pub discovered_bounds: Vec<BoundsSite>,
    /// Registro de todos los bucles descubiertos.
    pub discovered_loops: Vec<LoopSite>,
}

impl WpCtx {
    pub fn new(q_ret: Term, mode: CallMode) -> Self {
        Self::with_modes(q_ret, mode, BoundsMode::Ignore, WpTarget::Main)
    }

    pub fn with_modes(
        q_ret: Term,
        mode: CallMode,
        bounds_mode: BoundsMode,
        target: WpTarget,
    ) -> Self {
        Self {
            q_ret,
            mode,
            bounds_mode,
            target,
            loop_counter: 0,
            havoc_counter: 0,
            match_temp_counter: 0,
            discovered_calls: Vec::new(),
            discovered_bounds: Vec::new(),
            discovered_loops: Vec::new(),
        }
    }

    /// Calcula `wp(block, post)` doblando las sentencias desde el final hacia el inicio.
    pub fn wp_block(
        &mut self,
        block: &HirBlock,
        post: Term,
        ectx: &mut EncodeCtx<'_>,
    ) -> Result<Term, EncodeError> {
        self.wp_stmts(&block.stmts, post, ectx)
    }

    pub fn wp_stmts(
        &mut self,
        stmts: &[HirStmt],
        mut post: Term,
        ectx: &mut EncodeCtx<'_>,
    ) -> Result<Term, EncodeError> {
        for stmt in stmts.iter().rev() {
            post = self.wp_stmt(stmt, post, ectx)?;
        }
        Ok(post)
    }

    fn wp_stmt(
        &mut self,
        stmt: &HirStmt,
        post: Term,
        ectx: &mut EncodeCtx<'_>,
    ) -> Result<Term, EncodeError> {
        match &stmt.kind {
            HirStmtKind::Let { name, value, .. } => {
                let target_rt = ectx.lookup_var_resolved_type(name).cloned();
                self.wp_eval_expr_with_hint(
                    value,
                    target_rt.as_ref(),
                    ectx,
                    &mut |_this, val, _ectx| {
                        apply_assign_to_var(name, target_rt.as_ref(), &val, &post)
                    },
                )
            }
            HirStmtKind::Assign { target, value } => match &target.kind {
                HirExprKind::Ident(n) => {
                    let target_rt = ectx.lookup_var_resolved_type(n).cloned();
                    self.wp_eval_expr_with_hint(
                        value,
                        target_rt.as_ref(),
                        ectx,
                        &mut |_this, val, _ectx| {
                            apply_assign_to_var(n, target_rt.as_ref(), &val, &post)
                        },
                    )
                }
                HirExprKind::FieldAccess { .. } => {
                    let Some((root, fields)) = decompose_field_access(target) else {
                        return Err(EncodeError::unsupported(
                            "Asignación a campo sobre expresión compleja no soportada",
                        ));
                    };
                    let target_rt = ectx
                        .lookup_var_resolved_type(root)
                        .and_then(|rt| navigate_struct_field(rt, &fields))
                        .cloned();
                    let full_prefix = format!("{root}.{}", fields.join("."));
                    self.wp_eval_expr_with_hint(
                        value,
                        target_rt.as_ref(),
                        ectx,
                        &mut |_this, val, _ectx| {
                            apply_assign_to_var(&full_prefix, target_rt.as_ref(), &val, &post)
                        },
                    )
                }
                HirExprKind::Index { object, .. } => {
                    let HirExprKind::Ident(arr_name) = &object.kind else {
                        return Err(EncodeError::unsupported(
                            "Asignación a índice sobre expresión compleja no soportada",
                        ));
                    };
                    let (sel_term, target_calls, target_bounds) =
                        encode_expr_with_bounds(target, ectx, true)?;
                    let Term::Select(arr_t, idx_t) = sel_term else {
                        return Err(EncodeError::unsupported(
                            "Destino de asignación indexado inesperado",
                        ));
                    };
                    let q = self.wp_eval_expr(value, ectx, &mut |_this, val, _ectx| {
                        let val_term = val.into_scalar()?;
                        let store_term =
                            Term::Store(arr_t.clone(), idx_t.clone(), Box::new(val_term));
                        Ok(post.substitute(arr_name, &store_term))
                    })?;
                    let q = self.wrap_calls(target_calls, q);
                    Ok(self.wrap_bounds(target_bounds, q))
                }
                _ => Err(EncodeError::unsupported(
                    "Destino de asignación no soportado por el verificador",
                )),
            },
            HirStmtKind::If {
                condition,
                then_branch,
                else_branch,
            } => self.wp_eval_expr(condition, ectx, &mut |this, cond_val, ectx| {
                let cond_term = cond_val.into_scalar()?;
                let wp_then = this.wp_block(then_branch, post.clone(), ectx)?;
                let wp_else = match else_branch {
                    Some(els) => this.wp_block(els, post.clone(), ectx)?,
                    None => post.clone(),
                };
                Ok(Term::and(
                    Term::implies(cond_term.clone(), wp_then),
                    Term::implies(!cond_term, wp_else),
                ))
            }),
            HirStmtKind::Return(Some(expr)) => {
                let ret_rt = ectx.result_type.clone();
                self.wp_eval_expr_with_hint(
                    expr,
                    ret_rt.as_ref(),
                    ectx,
                    &mut |this, ret_val, ectx| {
                        let ret_rt = ectx.result_type.clone();
                        apply_assign_to_var("result", ret_rt.as_ref(), &ret_val, &this.q_ret)
                    },
                )
            }
            HirStmtKind::Return(None) => Ok(self.q_ret.clone()),
            HirStmtKind::Expr(expr) => {
                self.wp_eval_expr(expr, ectx, &mut |_this, _val, _ectx| Ok(post.clone()))
            }
            HirStmtKind::While {
                condition,
                invariants,
                decreases,
                body,
            } => self.wp_while(
                stmt,
                condition,
                invariants,
                decreases.as_ref(),
                body,
                post,
                ectx,
            ),
            HirStmtKind::For {
                binding,
                start,
                end,
                invariants,
                decreases,
                body,
            } => self.wp_for(
                stmt,
                binding,
                start,
                end,
                invariants,
                decreases.as_ref(),
                body,
                post,
                ectx,
            ),
            HirStmtKind::ParallelFor { .. } => Err(EncodeError::unsupported(
                "Sentencia 'parallel for' aún no soportada por el verificador WP",
            )),
            HirStmtKind::Arena { .. } => Err(EncodeError::unsupported(
                "Bloque 'arena' aún no soportado por el verificador WP",
            )),
        }
    }

    /// Evalúa una expresión en estilo continuación (`wp_eval_expr`) para soportar flujo de control
    /// de `?` y `match` (con brazos de expresión o bloque) en cualquier subexpresión.
    #[allow(clippy::type_complexity)]
    fn wp_eval_expr(
        &mut self,
        expr: &HirExpr,
        ectx: &mut EncodeCtx<'_>,
        cont: &mut dyn FnMut(
            &mut Self,
            EncodedValue,
            &mut EncodeCtx<'_>,
        ) -> Result<Term, EncodeError>,
    ) -> Result<Term, EncodeError> {
        self.wp_eval_expr_with_hint(expr, None, ectx, cont)
    }

    #[allow(clippy::type_complexity)]
    fn wp_eval_expr_with_hint(
        &mut self,
        expr: &HirExpr,
        hint: Option<&ResolvedType>,
        ectx: &mut EncodeCtx<'_>,
        cont: &mut dyn FnMut(
            &mut Self,
            EncodedValue,
            &mut EncodeCtx<'_>,
        ) -> Result<Term, EncodeError>,
    ) -> Result<Term, EncodeError> {
        if !has_control_flow(expr) {
            let (val, calls, bounds) = encode_expr_val_with_bounds(expr, ectx, true)?;
            let q = cont(self, val, ectx)?;
            let q = self.wrap_calls(calls, q);
            return Ok(self.wrap_bounds(bounds, q));
        }

        match &expr.kind {
            HirExprKind::Try { expr: inner } => {
                self.wp_eval_expr(inner, ectx, &mut |this, inner_val, ectx| {
                    let EncodedValue::Composite { ty, leaves } = inner_val else {
                        return Err(EncodeError::unsupported(
                            "Operador '?' requiere un operando 'Option' o 'Result'",
                        ));
                    };
                    let tag_t = leaves.get("tag").cloned().ok_or_else(|| {
                        EncodeError::unsupported("Operando de '?' carece de discriminante 'tag'")
                    })?;

                    let is_option = match &ty {
                        Some(ResolvedType::Option(_)) => true,
                        Some(ResolvedType::Result(_, _)) => false,
                        _ => match &ectx.result_type {
                            Some(ResolvedType::Option(_)) => true,
                            Some(ResolvedType::Result(_, _)) => false,
                            _ => leaves.keys().any(|k| k == "some" || k.starts_with("some.")),
                        },
                    };

                    if is_option {
                        let inner_ty = match &ty {
                            Some(ResolvedType::Option(it))
                                if !matches!(**it, ResolvedType::Unknown) =>
                            {
                                Some((**it).clone())
                            }
                            _ => infer_hir_expr_resolved_type(inner, ectx)
                                .ok()
                                .and_then(|rt| match rt {
                                    ResolvedType::Option(it)
                                        if !matches!(*it, ResolvedType::Unknown) =>
                                    {
                                        Some(*it)
                                    }
                                    _ => None,
                                })
                                .or_else(|| {
                                    hint.filter(|h| !matches!(h, ResolvedType::Unknown))
                                        .cloned()
                                }),
                        };
                        let mut err_subst = BTreeMap::new();
                        err_subst.insert("result.tag".to_string(), Term::Int(0));
                        if let Some(ResolvedType::Option(ret_inner)) = &ectx.result_type {
                            for leaf in ret_inner.leaves() {
                                err_subst.insert(
                                    join_leaf("result.some", &leaf.suffix),
                                    default_term_for_sort(&leaf.sort),
                                );
                            }
                        }
                        let wp_err = this.q_ret.substitute_many(&err_subst);

                        let unwrapped = extract_payload_prefix(&leaves, "some", inner_ty.as_ref());
                        let saved_counts = (
                            this.discovered_calls.len(),
                            this.discovered_bounds.len(),
                            this.discovered_loops.len(),
                        );
                        match cont(this, unwrapped, ectx) {
                            Ok(wp_ok) => Ok(Term::and(
                                Term::implies(Term::eq(tag_t.clone(), Term::Int(0)), wp_err),
                                Term::implies(Term::eq(tag_t, Term::Int(1)), wp_ok),
                            )),
                            Err(err) => {
                                if tag_t == Term::Int(0) {
                                    this.discovered_calls.truncate(saved_counts.0);
                                    this.discovered_bounds.truncate(saved_counts.1);
                                    this.discovered_loops.truncate(saved_counts.2);
                                    Ok(Term::implies(Term::eq(tag_t, Term::Int(0)), wp_err))
                                } else {
                                    Err(err)
                                }
                            }
                        }
                    } else {
                        let ok_ty = match &ty {
                            Some(ResolvedType::Result(ok, _))
                                if !matches!(**ok, ResolvedType::Unknown) =>
                            {
                                Some((**ok).clone())
                            }
                            _ => infer_hir_expr_resolved_type(inner, ectx)
                                .ok()
                                .and_then(|rt| match rt {
                                    ResolvedType::Result(ok, _)
                                        if !matches!(*ok, ResolvedType::Unknown) =>
                                    {
                                        Some(*ok)
                                    }
                                    _ => None,
                                })
                                .or_else(|| {
                                    hint.filter(|h| !matches!(h, ResolvedType::Unknown))
                                        .cloned()
                                }),
                        };
                        let mut err_subst = BTreeMap::new();
                        err_subst.insert("result.tag".to_string(), Term::Int(1));
                        if let Some(ResolvedType::Result(ret_ok, ret_err)) = &ectx.result_type {
                            for leaf in ret_ok.leaves() {
                                err_subst.insert(
                                    join_leaf("result.ok", &leaf.suffix),
                                    default_term_for_sort(&leaf.sort),
                                );
                            }
                            for leaf in ret_err.leaves() {
                                let src_key = join_leaf("err", &leaf.suffix);
                                let term = leaves
                                    .get(&src_key)
                                    .cloned()
                                    .unwrap_or_else(|| default_term_for_sort(&leaf.sort));
                                err_subst.insert(join_leaf("result.err", &leaf.suffix), term);
                            }
                        } else {
                            for (k, v) in &leaves {
                                if k == "err" || k.starts_with("err.") {
                                    err_subst.insert(format!("result.{k}"), v.clone());
                                }
                            }
                        }
                        let wp_err = this.q_ret.substitute_many(&err_subst);

                        let unwrapped = extract_payload_prefix(&leaves, "ok", ok_ty.as_ref());
                        let saved_counts = (
                            this.discovered_calls.len(),
                            this.discovered_bounds.len(),
                            this.discovered_loops.len(),
                        );
                        match cont(this, unwrapped, ectx) {
                            Ok(wp_ok) => Ok(Term::and(
                                Term::implies(Term::eq(tag_t.clone(), Term::Int(1)), wp_err),
                                Term::implies(Term::eq(tag_t, Term::Int(0)), wp_ok),
                            )),
                            Err(err) => {
                                if tag_t == Term::Int(1) {
                                    this.discovered_calls.truncate(saved_counts.0);
                                    this.discovered_bounds.truncate(saved_counts.1);
                                    this.discovered_loops.truncate(saved_counts.2);
                                    Ok(Term::implies(Term::eq(tag_t, Term::Int(1)), wp_err))
                                } else {
                                    Err(err)
                                }
                            }
                        }
                    }
                })
            }
            HirExprKind::Match { scrutinee, arms } => {
                self.wp_eval_expr(scrutinee, ectx, &mut |this, scrut_val, ectx| {
                    if arms.is_empty() {
                        return Err(EncodeError::unsupported("Expresión 'match' sin brazos"));
                    }

                    // Evaluar `cont` una sola vez usando una variable fresca para no duplicar
                    // llamadas ni sitios de límites en `discovered_calls` / `discovered_bounds`.
                    let match_rt = infer_hir_expr_resolved_type(expr, ectx)
                        .unwrap_or(ResolvedType::Unknown)
                        .resolve_unknowns_to_int();
                    let temp_id = this.match_temp_counter;
                    this.match_temp_counter += 1;
                    let temp_base = format!("match#tmp#{temp_id}");
                    let temp_val = EncodedValue::from_var_and_type(&temp_base, &match_rt);
                    let post_after = cont(this, temp_val, ectx)?;

                    let mut running_uncovered = Term::Bool(true);
                    let mut prior_conds: Vec<Term> = Vec::new();
                    let mut arm_wps = Vec::with_capacity(arms.len());

                    for arm in arms {
                        let (arm_cond, bindings) =
                            decode_match_pattern(&scrut_val, &arm.pattern, ectx)?;
                        let guard_i = if is_disjoint_from_all(&arm_cond, &prior_conds) {
                            arm_cond.clone()
                        } else {
                            Term::and(running_uncovered.clone(), arm_cond.clone())
                        };
                        prior_conds.push(arm_cond.clone());
                        running_uncovered = Term::and(running_uncovered, !arm_cond);

                        let mut binding_map = BTreeMap::new();
                        let mut saved_types = Vec::new();
                        let mut saved_sorts = Vec::new();
                        let mut saved_local_sorts = Vec::new();

                        for (b_name, b_ty, b_val) in bindings {
                            if let Some(ty) = &b_ty {
                                saved_types.push((
                                    b_name.clone(),
                                    ectx.local_types.insert(b_name.clone(), ty.clone()),
                                ));
                            }
                            match &b_val {
                                EncodedValue::Scalar(t) => {
                                    let s = t.infer_sort(ectx.sorts);
                                    saved_sorts.push((
                                        b_name.clone(),
                                        ectx.sorts.insert(b_name.clone(), s.clone()),
                                    ));
                                    saved_local_sorts.push((
                                        b_name.clone(),
                                        ectx.local_sorts.insert(b_name.clone(), s),
                                    ));
                                    binding_map.insert(b_name, t.clone());
                                }
                                EncodedValue::Composite { ty, leaves } => {
                                    for (suf, t) in leaves {
                                        let full = join_leaf(&b_name, suf);
                                        let s = t.infer_sort(ectx.sorts);
                                        saved_sorts.push((
                                            full.clone(),
                                            ectx.sorts.insert(full.clone(), s.clone()),
                                        ));
                                        saved_local_sorts.push((
                                            full.clone(),
                                            ectx.local_sorts.insert(full.clone(), s),
                                        ));
                                        binding_map.insert(full, t.clone());
                                    }
                                    if let Some(rt) = ty {
                                        for leaf in rt.leaves() {
                                            let full = join_leaf(&b_name, &leaf.suffix);
                                            binding_map.entry(full).or_insert_with(|| {
                                                default_term_for_sort(&leaf.sort)
                                            });
                                        }
                                    }
                                }
                            }
                        }

                        // Proteger variables libres de `post_after` y `this.q_ret` que coincidan
                        // con los bindings del patrón (alpha-renaming capture-avoiding).
                        let mut shadowed_free = post_after.free_vars();
                        shadowed_free.extend(this.q_ret.free_vars());
                        let mut sh_rename = BTreeMap::new();
                        let mut sh_restore = BTreeMap::new();
                        for (idx, k) in binding_map.keys().enumerate() {
                            if shadowed_free.contains(k) {
                                let sh = format!("{k}#sh#{temp_id}#{idx}");
                                sh_rename.insert(k.clone(), Term::Var(sh.clone()));
                                sh_restore.insert(sh, Term::Var(k.clone()));
                            }
                        }
                        let safe_post = post_after.substitute_many(&sh_rename);
                        let saved_q_ret = if sh_rename.is_empty() {
                            None
                        } else {
                            let renamed_q = this.q_ret.substitute_many(&sh_rename);
                            Some(std::mem::replace(&mut this.q_ret, renamed_q))
                        };

                        let arm_res = match &arm.body {
                            HirMatchArmBody::Expr(arm_expr) => this.wp_eval_expr_with_hint(
                                arm_expr,
                                Some(&match_rt),
                                ectx,
                                &mut |_t, arm_val, _ectx| {
                                    apply_assign_to_var(
                                        &temp_base,
                                        Some(&match_rt),
                                        &arm_val,
                                        &safe_post,
                                    )
                                },
                            ),
                            HirMatchArmBody::Block(block) => this.wp_block(block, safe_post, ectx),
                        };

                        if let Some(orig_q) = saved_q_ret {
                            this.q_ret = orig_q;
                        }
                        for (k, prev) in saved_local_sorts.into_iter().rev() {
                            match prev {
                                Some(s) => {
                                    ectx.local_sorts.insert(k, s);
                                }
                                None => {
                                    ectx.local_sorts.remove(&k);
                                }
                            }
                        }
                        for (k, prev) in saved_sorts.into_iter().rev() {
                            match prev {
                                Some(s) => {
                                    ectx.sorts.insert(k, s);
                                }
                                None => {
                                    ectx.sorts.remove(&k);
                                }
                            }
                        }
                        for (k, prev) in saved_types.into_iter().rev() {
                            match prev {
                                Some(t) => {
                                    ectx.local_types.insert(k, t);
                                }
                                None => {
                                    ectx.local_types.remove(&k);
                                }
                            }
                        }

                        let mut arm_wp = arm_res?;
                        if !binding_map.is_empty() {
                            arm_wp = arm_wp.substitute_many(&binding_map);
                        }
                        if !sh_restore.is_empty() {
                            arm_wp = arm_wp.substitute_many(&sh_restore);
                        }
                        arm_wps.push(Term::implies(guard_i, arm_wp));
                    }

                    Ok(Term::and_all(arm_wps))
                })
            }
            HirExprKind::Unary { op, expr: inner } => {
                self.wp_eval_expr(inner, ectx, &mut |this, val, ectx| {
                    let t = val.into_scalar()?;
                    let out = match op {
                        UnaryOp::Not => !t,
                        UnaryOp::Neg => Term::Neg(Box::new(t)),
                    };
                    cont(this, EncodedValue::Scalar(out), ectx)
                })
            }
            HirExprKind::Binary { left, op, right } => {
                self.wp_eval_expr(left, ectx, &mut |this, lval, ectx| {
                    let lt = lval.into_scalar()?;
                    match op {
                        BinaryOp::And => {
                            let wp_true =
                                this.wp_eval_expr(right, ectx, &mut |t2, rval, ectx2| {
                                    let rt = rval.into_scalar()?;
                                    cont(t2, EncodedValue::Scalar(Term::and(lt.clone(), rt)), ectx2)
                                })?;
                            let wp_false =
                                cont(this, EncodedValue::Scalar(Term::Bool(false)), ectx)?;
                            Ok(Term::and(
                                Term::implies(lt.clone(), wp_true),
                                Term::implies(!lt, wp_false),
                            ))
                        }
                        BinaryOp::Or => {
                            let wp_true = cont(this, EncodedValue::Scalar(Term::Bool(true)), ectx)?;
                            let wp_false =
                                this.wp_eval_expr(right, ectx, &mut |t2, rval, ectx2| {
                                    let rt = rval.into_scalar()?;
                                    cont(t2, EncodedValue::Scalar(Term::or(lt.clone(), rt)), ectx2)
                                })?;
                            Ok(Term::and(
                                Term::implies(lt.clone(), wp_true),
                                Term::implies(!lt, wp_false),
                            ))
                        }
                        BinaryOp::Implies => {
                            let wp_true =
                                this.wp_eval_expr(right, ectx, &mut |t2, rval, ectx2| {
                                    let rt = rval.into_scalar()?;
                                    cont(
                                        t2,
                                        EncodedValue::Scalar(Term::implies(lt.clone(), rt)),
                                        ectx2,
                                    )
                                })?;
                            let wp_false =
                                cont(this, EncodedValue::Scalar(Term::Bool(true)), ectx)?;
                            Ok(Term::and(
                                Term::implies(lt.clone(), wp_true),
                                Term::implies(!lt, wp_false),
                            ))
                        }
                        _ => this.wp_eval_expr(right, ectx, &mut |t2, rval, ectx2| {
                            let rt = rval.into_scalar()?;
                            let term = match op {
                                BinaryOp::Eq => Term::cmp(CmpOp::Eq, lt.clone(), rt),
                                BinaryOp::Ne => Term::cmp(CmpOp::Ne, lt.clone(), rt),
                                BinaryOp::Lt => Term::cmp(CmpOp::Lt, lt.clone(), rt),
                                BinaryOp::Le => Term::cmp(CmpOp::Le, lt.clone(), rt),
                                BinaryOp::Gt => Term::cmp(CmpOp::Gt, lt.clone(), rt),
                                BinaryOp::Ge => Term::cmp(CmpOp::Ge, lt.clone(), rt),
                                BinaryOp::Add => Term::arith(ArithOp::Add, lt.clone(), rt),
                                BinaryOp::Sub => Term::arith(ArithOp::Sub, lt.clone(), rt),
                                BinaryOp::Mul => Term::arith(ArithOp::Mul, lt.clone(), rt),
                                BinaryOp::Div => Term::arith(ArithOp::Div, lt.clone(), rt),
                                BinaryOp::Mod => Term::arith(ArithOp::Mod, lt.clone(), rt),
                                BinaryOp::And | BinaryOp::Or | BinaryOp::Implies => unreachable!(),
                            };
                            cont(t2, EncodedValue::Scalar(term), ectx2)
                        }),
                    }
                })
            }
            HirExprKind::FieldAccess { object, field } => {
                self.wp_eval_expr(object, ectx, &mut |this, obj_val, ectx| {
                    let fval = extract_field_value(&obj_val, field)?;
                    cont(this, fval, ectx)
                })
            }
            HirExprKind::StructLit { path, fields } => {
                let struct_rt = resolve_struct_from_path(ectx.module, ectx.caller_mod, path)?;
                let field_hints: Vec<Option<ResolvedType>> = match &struct_rt {
                    ResolvedType::Struct {
                        fields: decl_fields,
                        ..
                    } => fields
                        .iter()
                        .map(|f| {
                            decl_fields
                                .iter()
                                .find(|df| df.name == f.name)
                                .map(|df| df.ty.clone())
                        })
                        .collect(),
                    _ => vec![None; fields.len()],
                };
                let mut acc_fields: Vec<(String, EncodedValue)> = Vec::with_capacity(fields.len());
                self.wp_eval_struct_fields(
                    fields,
                    &field_hints,
                    0,
                    &mut acc_fields,
                    ectx,
                    &mut |this, built_fields, ectx| {
                        let ResolvedType::Struct {
                            fields: decl_fields,
                            ..
                        } = &struct_rt
                        else {
                            unreachable!()
                        };
                        let mut leaves = BTreeMap::new();
                        for (fname, fval) in built_fields {
                            let df = decl_fields.iter().find(|df| df.name == *fname).ok_or_else(
                                || {
                                    EncodeError::unsupported(format!(
                                        "Campo desconocido '{fname}' en literal struct"
                                    ))
                                },
                            )?;
                            for (suf, t) in materialize_leaves(fval, &df.ty)? {
                                leaves.insert(join_leaf(fname, &suf), t);
                            }
                        }
                        cont(
                            this,
                            EncodedValue::Composite {
                                ty: Some(struct_rt.clone()),
                                leaves,
                            },
                            ectx,
                        )
                    },
                )
            }
            HirExprKind::Call { callee, args } => {
                let mut arg_hints: Vec<Option<ResolvedType>> = Vec::new();
                if let Some(target_id) = resolve_callee(ectx.module, ectx.caller_mod, callee) {
                    if let Some(node) = ectx.module.get(&target_id) {
                        if let HirNodeKind::Function(callee_fn) = &node.kind {
                            for p in &callee_fn.params {
                                arg_hints.push(
                                    resolve_type_expr(
                                        ectx.module,
                                        node.hot_module.as_deref(),
                                        &p.ty,
                                        0,
                                    )
                                    .ok(),
                                );
                            }
                        }
                    }
                } else if args.len() == 1 {
                    let ctor_hint = match &callee.kind {
                        HirExprKind::Path(segs) => {
                            let strs: Vec<&str> = segs.iter().map(String::as_str).collect();
                            match strs.as_slice() {
                                ["Option", "Some"] => match hint {
                                    Some(ResolvedType::Option(it)) => Some((**it).clone()),
                                    _ => None,
                                },
                                ["Result", "Ok"] => match hint {
                                    Some(ResolvedType::Result(ok, _)) => Some((**ok).clone()),
                                    _ => None,
                                },
                                ["Result", "Err"] => match hint {
                                    Some(ResolvedType::Result(_, err)) => Some((**err).clone()),
                                    _ => None,
                                },
                                _ => None,
                            }
                        }
                        HirExprKind::Ident(name)
                            if ectx.lookup_var_sort(name).is_none()
                                && ectx.lookup_var_resolved_type(name).is_none() =>
                        {
                            match name.as_str() {
                                "Some" => match hint {
                                    Some(ResolvedType::Option(it)) => Some((**it).clone()),
                                    _ => None,
                                },
                                "Ok" => match hint {
                                    Some(ResolvedType::Result(ok, _)) => Some((**ok).clone()),
                                    _ => None,
                                },
                                "Err" => match hint {
                                    Some(ResolvedType::Result(_, err)) => Some((**err).clone()),
                                    _ => None,
                                },
                                _ => None,
                            }
                        }
                        _ => None,
                    };
                    if let Some(h) = ctor_hint {
                        arg_hints.push(Some(h));
                    }
                }
                let mut eval_args: Vec<EncodedValue> = Vec::with_capacity(args.len());
                self.wp_eval_expr_list(
                    args,
                    &arg_hints,
                    0,
                    &mut eval_args,
                    ectx,
                    &mut |this, vals, ectx| {
                        let (res_val, calls) = encode_call_vals(expr, callee, vals, ectx, true)?;
                        let q = cont(this, res_val, ectx)?;
                        Ok(this.wrap_calls(calls, q))
                    },
                )
            }
            HirExprKind::ArrayLit(elems) => {
                let mut eval_elems: Vec<EncodedValue> = Vec::with_capacity(elems.len());
                self.wp_eval_expr_list(
                    elems,
                    &[],
                    0,
                    &mut eval_elems,
                    ectx,
                    &mut |this, vals, ectx| {
                        let lit_id = ectx.array_lit_counter;
                        ectx.array_lit_counter += 1;
                        let base_name = format!("arr#lit#{lit_id}");
                        let mut elem_sort = Sort::Int;
                        let mut elem_terms = Vec::with_capacity(vals.len());
                        for (i, v) in vals.iter().enumerate() {
                            let t = v.clone().into_scalar()?;
                            if i == 0 {
                                elem_sort = t.infer_sort(ectx.sorts);
                            }
                            elem_terms.push(t);
                        }
                        ectx.sorts
                            .insert(base_name.clone(), Sort::Array(Box::new(elem_sort)));
                        ectx.array_lit_lens.insert(base_name.clone(), vals.len());
                        let mut acc = Term::Var(base_name);
                        for (i, val) in elem_terms.into_iter().enumerate() {
                            acc = Term::Store(
                                Box::new(acc),
                                Box::new(Term::Int(i as i128)),
                                Box::new(val),
                            );
                        }
                        cont(this, EncodedValue::Scalar(acc), ectx)
                    },
                )
            }
            HirExprKind::Index { object, index } => {
                self.wp_eval_expr(object, ectx, &mut |this, arr_val, ectx| {
                    let arr_t = arr_val.into_scalar()?;
                    this.wp_eval_expr(index, ectx, &mut |t2, idx_val, ectx2| {
                        let idx_t = idx_val.into_scalar()?;
                        let b_idx = ectx2.bounds_counter;
                        ectx2.bounds_counter += 1;
                        let site = BoundsSite {
                            index: b_idx,
                            idx: idx_t.clone(),
                            len: Term::ArrayLen(Box::new(arr_t.clone())),
                            guard: Term::and_all(ectx2.guards.clone()),
                            span: expr.span.clone(),
                        };
                        let q = cont(
                            t2,
                            EncodedValue::Scalar(Term::Select(
                                Box::new(arr_t.clone()),
                                Box::new(idx_t),
                            )),
                            ectx2,
                        )?;
                        Ok(t2.wrap_bounds(vec![site], q))
                    })
                })
            }
            _ => {
                let (val, calls, bounds) = encode_expr_val_with_bounds(expr, ectx, true)?;
                let q = cont(self, val, ectx)?;
                let q = self.wrap_calls(calls, q);
                Ok(self.wrap_bounds(bounds, q))
            }
        }
    }

    #[allow(clippy::type_complexity)]
    fn wp_eval_expr_list(
        &mut self,
        exprs: &[HirExpr],
        hints: &[Option<ResolvedType>],
        idx: usize,
        acc: &mut Vec<EncodedValue>,
        ectx: &mut EncodeCtx<'_>,
        cont: &mut dyn FnMut(
            &mut Self,
            &[EncodedValue],
            &mut EncodeCtx<'_>,
        ) -> Result<Term, EncodeError>,
    ) -> Result<Term, EncodeError> {
        if idx >= exprs.len() {
            return cont(self, acc, ectx);
        }
        let hint = hints.get(idx).and_then(|h| h.as_ref());
        self.wp_eval_expr_with_hint(&exprs[idx], hint, ectx, &mut |this, val, ectx| {
            acc.push(val);
            let res = this.wp_eval_expr_list(exprs, hints, idx + 1, acc, ectx, cont);
            acc.pop();
            res
        })
    }

    #[allow(clippy::type_complexity)]
    fn wp_eval_struct_fields(
        &mut self,
        fields: &[blodus_hir::HirStructLitField],
        hints: &[Option<ResolvedType>],
        idx: usize,
        acc: &mut Vec<(String, EncodedValue)>,
        ectx: &mut EncodeCtx<'_>,
        cont: &mut dyn FnMut(
            &mut Self,
            &[(String, EncodedValue)],
            &mut EncodeCtx<'_>,
        ) -> Result<Term, EncodeError>,
    ) -> Result<Term, EncodeError> {
        if idx >= fields.len() {
            return cont(self, acc, ectx);
        }
        let hint = hints.get(idx).and_then(|h| h.as_ref());
        self.wp_eval_expr_with_hint(&fields[idx].value, hint, ectx, &mut |this, val, ectx| {
            acc.push((fields[idx].name.clone(), val));
            let res = this.wp_eval_struct_fields(fields, hints, idx + 1, acc, ectx, cont);
            acc.pop();
            res
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn wp_while(
        &mut self,
        stmt: &HirStmt,
        condition: &HirExpr,
        invariants: &[HirExpr],
        decreases: Option<&HirExpr>,
        body: &HirBlock,
        post: Term,
        ectx: &mut EncodeCtx<'_>,
    ) -> Result<Term, EncodeError> {
        let loop_id = self.loop_counter;
        self.loop_counter += 1;

        let mut mod_vars = BTreeSet::new();
        let mut inner_locals = BTreeSet::new();
        collect_modified_vars(body, &mut inner_locals, &mut mod_vars);

        let (havoc_id, havoc_map, havoc_assume) = self.build_havoc(&mod_vars, ectx)?;

        let (cond_t, cond_calls, cond_bounds) = encode_expr_with_bounds(condition, ectx, true)?;
        let mut inv_terms = Vec::with_capacity(invariants.len());
        let mut inv_bounds = Vec::with_capacity(invariants.len());
        for inv in invariants {
            let (it, _, ib) = encode_expr_with_bounds(inv, ectx, false)?;
            inv_terms.push(it);
            inv_bounds.push(ib);
        }
        let (dec_t, dec_bounds) = match decreases {
            Some(d) => {
                let (dt, _, db) = encode_expr_with_bounds(d, ectx, false)?;
                (Some(dt), db)
            }
            None => (None, Vec::new()),
        };

        self.discovered_bounds.extend(cond_bounds.iter().cloned());
        for ib in &inv_bounds {
            self.discovered_bounds.extend(ib.iter().cloned());
        }
        self.discovered_bounds.extend(dec_bounds.iter().cloned());
        self.discovered_loops.push(LoopSite {
            index: loop_id,
            span: stmt.span.clone(),
            invariant_spans: invariants.iter().map(|e| e.span.clone()).collect(),
            for_impl_span: None,
            decreases_span: decreases.map(|e| e.span.clone()),
        });

        let i_all = Term::and_all(inv_terms.clone());

        self.finish_loop(
            loop_id,
            havoc_id,
            &havoc_map,
            &havoc_assume,
            &i_all,
            None,
            &cond_t,
            &cond_calls,
            &cond_bounds,
            &inv_terms,
            &inv_terms,
            &inv_bounds,
            dec_t.as_ref(),
            &dec_bounds,
            None,
            body,
            post,
            ectx,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn wp_for(
        &mut self,
        stmt: &HirStmt,
        binding: &str,
        start: &HirExpr,
        end: &HirExpr,
        invariants: &[HirExpr],
        decreases: Option<&HirExpr>,
        body: &HirBlock,
        post: Term,
        ectx: &mut EncodeCtx<'_>,
    ) -> Result<Term, EncodeError> {
        let loop_id = self.loop_counter;
        self.loop_counter += 1;

        let (start_t_raw, start_calls, start_bounds) = encode_expr_with_bounds(start, ectx, true)?;
        let (end_t_raw, end_calls, end_bounds) = encode_expr_with_bounds(end, ectx, true)?;
        self.discovered_bounds.extend(start_bounds.iter().cloned());
        self.discovered_bounds.extend(end_bounds.iter().cloned());

        if let WpTarget::Main = self.target {
            if let BoundsMode::AssertOnly(target_b) = self.bounds_mode {
                if let Some(site) = start_bounds
                    .iter()
                    .chain(end_bounds.iter())
                    .find(|s| s.index == target_b)
                {
                    return Ok(bounds_check_term(site));
                }
            }
            if let CallMode::AssertOnly(target_c) = self.mode {
                if start_calls.iter().any(|c| c.index == target_c)
                    || end_calls.iter().any(|c| c.index == target_c)
                {
                    let q = self.wrap_calls(end_calls, Term::Bool(true));
                    return Ok(self.wrap_calls(start_calls, q));
                }
            }
        }

        let mut mod_vars = BTreeSet::new();
        let mut inner_locals = BTreeSet::new();
        inner_locals.insert(binding.to_string());
        collect_modified_vars(body, &mut inner_locals, &mut mod_vars);
        mod_vars.insert(binding.to_string());

        let (havoc_id, havoc_map, mut havoc_assume) = self.build_havoc(&mod_vars, ectx)?;

        let mut extra_freezes = Vec::new();
        let start_t = if start_t_raw
            .free_vars()
            .iter()
            .any(|v| havoc_map.contains_key(v))
        {
            let fv = format!("for#start#{havoc_id}");
            ectx.sorts.insert(fv.clone(), Sort::Int);
            let ft = Term::Var(fv);
            extra_freezes.push(Term::eq(ft.clone(), start_t_raw.clone()));
            ft
        } else {
            start_t_raw.clone()
        };
        let end_t = if end_t_raw
            .free_vars()
            .iter()
            .any(|v| havoc_map.contains_key(v))
        {
            let fv = format!("for#end#{havoc_id}");
            ectx.sorts.insert(fv.clone(), Sort::Int);
            let ft = Term::Var(fv);
            extra_freezes.push(Term::eq(ft.clone(), end_t_raw.clone()));
            ft
        } else {
            end_t_raw.clone()
        };
        if !extra_freezes.is_empty() {
            havoc_assume = Term::and(havoc_assume, Term::and_all(extra_freezes));
        }

        let mut inv_terms = Vec::with_capacity(invariants.len());
        let mut inv_bounds = Vec::with_capacity(invariants.len());
        for inv in invariants {
            let (it, _, ib) = encode_expr_with_bounds(inv, ectx, false)?;
            inv_terms.push(it);
            inv_bounds.push(ib);
        }
        let (dec_t, dec_bounds) = match decreases {
            Some(d) => {
                let (dt, _, db) = encode_expr_with_bounds(d, ectx, false)?;
                (dt, db)
            }
            None => (
                Term::arith(ArithOp::Sub, end_t.clone(), Term::Var(binding.to_string())),
                Vec::new(),
            ),
        };

        for ib in &inv_bounds {
            self.discovered_bounds.extend(ib.iter().cloned());
        }
        self.discovered_bounds.extend(dec_bounds.iter().cloned());
        self.discovered_loops.push(LoopSite {
            index: loop_id,
            span: stmt.span.clone(),
            invariant_spans: invariants.iter().map(|e| e.span.clone()).collect(),
            for_impl_span: Some(stmt.span.clone()),
            decreases_span: Some(
                decreases
                    .map(|e| e.span.clone())
                    .unwrap_or_else(|| stmt.span.clone()),
            ),
        });

        let max_se = Term::Ite(
            Box::new(Term::cmp(CmpOp::Ge, start_t.clone(), end_t.clone())),
            Box::new(start_t.clone()),
            Box::new(end_t.clone()),
        );
        let impl_inv = Term::and(
            Term::cmp(CmpOp::Le, start_t.clone(), Term::Var(binding.to_string())),
            Term::cmp(CmpOp::Le, Term::Var(binding.to_string()), max_se),
        );
        let cond_t = Term::cmp(CmpOp::Lt, Term::Var(binding.to_string()), end_t);

        let mut all_invs = Vec::with_capacity(1 + inv_terms.len());
        all_invs.push(impl_inv.clone());
        all_invs.extend(inv_terms.iter().cloned());
        let i_all = Term::and_all(all_invs);

        let inv_entry_terms: Vec<Term> = inv_terms
            .iter()
            .map(|t| t.substitute(binding, &start_t_raw))
            .collect();

        let loop_res = self.finish_loop(
            loop_id,
            havoc_id,
            &havoc_map,
            &havoc_assume,
            &i_all,
            Some(&impl_inv),
            &cond_t,
            &[],
            &[],
            &inv_entry_terms,
            &inv_terms,
            &inv_bounds,
            Some(&dec_t),
            &dec_bounds,
            Some((binding, &start_t_raw)),
            body,
            post,
            ectx,
        )?;

        let q = self.wrap_calls(end_calls, loop_res);
        Ok(self.wrap_calls(start_calls, q))
    }

    #[allow(clippy::too_many_arguments)]
    fn finish_loop(
        &mut self,
        loop_id: usize,
        havoc_id: usize,
        havoc_map: &BTreeMap<String, Term>,
        havoc_assume: &Term,
        i_all: &Term,
        impl_inv: Option<&Term>,
        cond_t: &Term,
        cond_calls: &[CallSite],
        cond_bounds: &[BoundsSite],
        inv_entry_terms: &[Term],
        inv_terms: &[Term],
        inv_bounds: &[Vec<BoundsSite>],
        dec_t: Option<&Term>,
        dec_bounds: &[BoundsSite],
        for_info: Option<(&str, &Term)>,
        body: &HirBlock,
        post: Term,
        ectx: &mut EncodeCtx<'_>,
    ) -> Result<Term, EncodeError> {
        let apply_for_step = |t: Term| -> Term {
            if let Some((binding, _)) = for_info {
                let next_var =
                    Term::arith(ArithOp::Add, Term::Var(binding.to_string()), Term::Int(1));
                t.substitute(binding, &next_var)
            } else {
                t
            }
        };

        let i_all_havoc = i_all.substitute_many(havoc_map);
        let cond_havoc = cond_t.substitute_many(havoc_map);
        let ante_no_cond = Term::and(havoc_assume.clone(), i_all_havoc);
        let ante_cond = Term::and(ante_no_cond.clone(), cond_havoc);

        if let WpTarget::LoopObligation {
            loop_id: target_id,
            kind,
        } = self.target
        {
            if target_id == loop_id {
                return match kind {
                    LoopObKind::InvariantInitiation(idx) => Ok(inv_entry_terms[idx].clone()),
                    LoopObKind::InvariantPreservation(idx) => {
                        let goal = apply_for_step(inv_terms[idx].clone());
                        let saved_q_ret = std::mem::replace(&mut self.q_ret, Term::Bool(true));
                        let saved_mode = self.mode;
                        let saved_bmode = self.bounds_mode;
                        let saved_target = self.target;
                        self.mode = CallMode::AssumeAll;
                        self.bounds_mode = BoundsMode::Ignore;
                        self.target = WpTarget::Main;
                        let body_wp = self.wp_block(body, goal, ectx)?;
                        self.q_ret = saved_q_ret;
                        self.mode = saved_mode;
                        self.bounds_mode = saved_bmode;
                        self.target = saved_target;
                        let vc = Term::implies(Term::and(i_all.clone(), cond_t.clone()), body_wp)
                            .substitute_many(havoc_map);
                        Ok(Term::implies(havoc_assume.clone(), vc))
                    }
                    LoopObKind::ImplicitInvariantPreservation => {
                        let Some(impl_t) = impl_inv else {
                            return Ok(Term::Bool(true));
                        };
                        let goal = apply_for_step(impl_t.clone());
                        let saved_q_ret = std::mem::replace(&mut self.q_ret, Term::Bool(true));
                        let saved_mode = self.mode;
                        let saved_bmode = self.bounds_mode;
                        let saved_target = self.target;
                        self.mode = CallMode::AssumeAll;
                        self.bounds_mode = BoundsMode::Ignore;
                        self.target = WpTarget::Main;
                        let body_wp = self.wp_block(body, goal, ectx)?;
                        self.q_ret = saved_q_ret;
                        self.mode = saved_mode;
                        self.bounds_mode = saved_bmode;
                        self.target = saved_target;
                        let vc = Term::implies(Term::and(i_all.clone(), cond_t.clone()), body_wp)
                            .substitute_many(havoc_map);
                        Ok(Term::implies(havoc_assume.clone(), vc))
                    }
                    LoopObKind::TerminationNonNegative => {
                        let dec = dec_t.expect("termination obligation requires decreases");
                        let v_havoc = dec.substitute_many(havoc_map);
                        Ok(Term::implies(
                            ante_cond,
                            Term::cmp(CmpOp::Ge, v_havoc, Term::Int(0)),
                        ))
                    }
                    LoopObKind::TerminationDecrease => {
                        let dec = dec_t.expect("termination obligation requires decreases");
                        let dec_next = apply_for_step(dec.clone());
                        let v0_name = format!("dec#v0#{havoc_id}");
                        ectx.sorts.insert(v0_name.clone(), Sort::Int);
                        let v0_var = Term::Var(v0_name);
                        let goal = Term::cmp(CmpOp::Lt, dec_next, v0_var.clone());
                        let saved_q_ret = std::mem::replace(&mut self.q_ret, Term::Bool(true));
                        let saved_mode = self.mode;
                        let saved_bmode = self.bounds_mode;
                        let saved_target = self.target;
                        self.mode = CallMode::AssumeAll;
                        self.bounds_mode = BoundsMode::Ignore;
                        self.target = WpTarget::Main;
                        let body_wp = self.wp_block(body, goal, ectx)?;
                        self.q_ret = saved_q_ret;
                        self.mode = saved_mode;
                        self.bounds_mode = saved_bmode;
                        self.target = saved_target;
                        let vc = Term::implies(
                            Term::and_all([
                                i_all.clone(),
                                cond_t.clone(),
                                Term::eq(v0_var, dec.clone()),
                            ]),
                            body_wp,
                        )
                        .substitute_many(havoc_map);
                        Ok(Term::implies(havoc_assume.clone(), vc))
                    }
                };
            }

            let loops_before = self.loop_counter;
            let saved_q_ret = std::mem::replace(&mut self.q_ret, Term::Bool(true));
            let body_wp = self.wp_block(body, Term::Bool(true), ectx)?;
            self.q_ret = saved_q_ret;
            if target_id >= loops_before && target_id < self.loop_counter {
                let vc = Term::implies(Term::and(i_all.clone(), cond_t.clone()), body_wp)
                    .substitute_many(havoc_map);
                return Ok(Term::implies(havoc_assume.clone(), vc));
            }
            return Ok(Term::implies(
                Term::and(ante_no_cond, !cond_t.substitute_many(havoc_map)),
                post.substitute_many(havoc_map),
            ));
        }

        if let BoundsMode::AssertOnly(target_b) = self.bounds_mode {
            if let Some(site) = cond_bounds.iter().find(|s| s.index == target_b) {
                return Ok(Term::implies(
                    ante_no_cond,
                    bounds_check_term(site).substitute_many(havoc_map),
                ));
            }
            for ib in inv_bounds {
                if let Some(site) = ib.iter().find(|s| s.index == target_b) {
                    let b_entry = bounds_check_term(site);
                    let b_entry_for = if let Some((binding, start_t_raw)) = for_info {
                        b_entry.substitute(binding, start_t_raw)
                    } else {
                        b_entry.clone()
                    };
                    let b_step = apply_for_step(b_entry);
                    let saved_q_ret = std::mem::replace(&mut self.q_ret, Term::Bool(true));
                    let saved_bmode = self.bounds_mode;
                    let saved_mode = self.mode;
                    self.bounds_mode = BoundsMode::Ignore;
                    self.mode = CallMode::AssumeAll;
                    let body_wp = self.wp_block(body, b_step, ectx)?;
                    self.q_ret = saved_q_ret;
                    self.bounds_mode = saved_bmode;
                    self.mode = saved_mode;
                    let vc = Term::implies(Term::and(i_all.clone(), cond_t.clone()), body_wp)
                        .substitute_many(havoc_map);
                    return Ok(Term::and(
                        b_entry_for,
                        Term::implies(havoc_assume.clone(), vc),
                    ));
                }
            }
            if let Some(site) = dec_bounds.iter().find(|s| s.index == target_b) {
                return Ok(Term::implies(
                    ante_cond,
                    bounds_check_term(site).substitute_many(havoc_map),
                ));
            }
        }

        if let CallMode::AssertOnly(target_c) = self.mode {
            if cond_calls.iter().any(|c| c.index == target_c) {
                let q = self.wrap_calls(cond_calls.to_vec(), Term::Bool(true));
                return Ok(Term::implies(ante_no_cond, q.substitute_many(havoc_map)));
            }
        }

        let calls_before = ectx.call_counter;
        let bounds_before = ectx.bounds_counter;
        let body_wp = self.wp_block(body, Term::Bool(true), ectx)?;

        if let CallMode::AssertOnly(target_c) = self.mode {
            if target_c >= calls_before && target_c < ectx.call_counter {
                let vc = Term::implies(Term::and(i_all.clone(), cond_t.clone()), body_wp)
                    .substitute_many(havoc_map);
                return Ok(Term::implies(havoc_assume.clone(), vc));
            }
            return Ok(Term::implies(
                Term::and(ante_no_cond, !cond_t.substitute_many(havoc_map)),
                post.substitute_many(havoc_map),
            ));
        }

        if let BoundsMode::AssertOnly(target_b) = self.bounds_mode {
            if target_b >= bounds_before && target_b < ectx.bounds_counter {
                let vc = Term::implies(Term::and(i_all.clone(), cond_t.clone()), body_wp)
                    .substitute_many(havoc_map);
                return Ok(Term::implies(havoc_assume.clone(), vc));
            }
            return Ok(Term::implies(
                Term::and(ante_no_cond, !cond_t.substitute_many(havoc_map)),
                post.substitute_many(havoc_map),
            ));
        }

        let exit_wp = Term::implies(
            Term::and(ante_no_cond.clone(), !cond_t.substitute_many(havoc_map)),
            post.substitute_many(havoc_map),
        );
        let early_vc = Term::implies(Term::and(i_all.clone(), cond_t.clone()), body_wp)
            .substitute_many(havoc_map);
        let early_wp = Term::implies(havoc_assume.clone(), early_vc);
        let mut combined = Term::and(exit_wp, early_wp);
        if !cond_calls.is_empty() {
            let cond_assumed = self.wrap_calls(cond_calls.to_vec(), Term::Bool(true));
            combined = Term::and(
                Term::implies(ante_no_cond, cond_assumed.substitute_many(havoc_map)),
                combined,
            );
        }
        Ok(combined)
    }

    fn build_havoc(
        &mut self,
        mod_vars: &BTreeSet<String>,
        ectx: &mut EncodeCtx<'_>,
    ) -> Result<(usize, BTreeMap<String, Term>, Term), EncodeError> {
        let havoc_id = self.havoc_counter;
        self.havoc_counter += 1;

        let mut expanded_vars = BTreeSet::new();
        for v in mod_vars {
            if let Some(rt) = ectx.lookup_var_resolved_type(v) {
                if rt.is_composite() {
                    for leaf in rt.leaves() {
                        expanded_vars.insert(join_leaf(v, &leaf.suffix));
                    }
                    continue;
                }
            }
            let prefix = format!("{v}.");
            let mut found_children = false;
            for k in ectx.sorts.keys().chain(ectx.local_sorts.keys()) {
                if !k.contains('#') && k.starts_with(&prefix) && !k.ends_with(".len") {
                    expanded_vars.insert(k.clone());
                    found_children = true;
                }
            }
            if !found_children {
                expanded_vars.insert(v.clone());
            }
        }

        let mut map = BTreeMap::new();
        let mut bounds_parts = Vec::new();

        for v in expanded_vars {
            let fresh = format!("{v}#loop#{havoc_id}");
            let sort = ectx.lookup_var_sort(&v).unwrap_or(Sort::Int);
            ectx.sorts.insert(fresh.clone(), sort.clone());
            let fresh_var = Term::Var(fresh);
            map.insert(v.clone(), fresh_var.clone());

            if matches!(sort, Sort::Array(_)) {
                bounds_parts.push(Term::eq(
                    Term::ArrayLen(Box::new(fresh_var.clone())),
                    Term::ArrayLen(Box::new(Term::Var(v.clone()))),
                ));
                bounds_parts.push(Term::cmp(
                    CmpOp::Ge,
                    Term::ArrayLen(Box::new(fresh_var.clone())),
                    Term::Int(0),
                ));
                bounds_parts.push(Term::cmp(
                    CmpOp::Le,
                    Term::ArrayLen(Box::new(fresh_var)),
                    Term::Int(i64::MAX as i128),
                ));
            } else if let Sort::Enum(ty_name) = &sort {
                let ids = ectx.enums.ids_for_type(ty_name);
                if !ids.is_empty() {
                    let dom = Term::or_all(
                        ids.into_iter()
                            .map(|id| Term::cmp(CmpOp::Eq, fresh_var.clone(), Term::Int(id))),
                    );
                    bounds_parts.push(dom);
                }
            } else if let Some(&tag_n) = ectx.tag_bounds.get(&v) {
                bounds_parts.push(Term::and(
                    Term::cmp(CmpOp::Ge, fresh_var.clone(), Term::Int(0)),
                    Term::cmp(CmpOp::Lt, fresh_var, Term::Int(tag_n as i128)),
                ));
            }
        }

        Ok((havoc_id, map, Term::and_all(bounds_parts)))
    }

    fn wrap_calls(&mut self, calls: Vec<CallSite>, mut q: Term) -> Term {
        for call in calls.into_iter().rev() {
            let assert_here = matches!(self.mode, CallMode::AssertOnly(idx) if idx == call.index);
            q = if assert_here {
                Term::and(call.pre.clone(), Term::implies(call.post.clone(), q))
            } else {
                Term::implies(Term::and(call.pre.clone(), call.post.clone()), q)
            };
            self.discovered_calls.push(call);
        }
        q
    }

    fn wrap_bounds(&mut self, bounds: Vec<BoundsSite>, mut q: Term) -> Term {
        for site in bounds.into_iter().rev() {
            if matches!(self.bounds_mode, BoundsMode::AssertOnly(idx) if idx == site.index) {
                q = Term::and(bounds_check_term(&site), q);
            }
            self.discovered_bounds.push(site);
        }
        q
    }
}

fn apply_assign_to_var(
    base: &str,
    target_rt: Option<&ResolvedType>,
    val: &EncodedValue,
    post: &Term,
) -> Result<Term, EncodeError> {
    if let Some(rt) = target_rt {
        if rt.is_composite() {
            let mat = materialize_leaves(val, rt)?;
            let mut subst = BTreeMap::new();
            for (suf, term) in mat {
                subst.insert(join_leaf(base, &suf), term);
            }
            return Ok(post.substitute_many(&subst));
        }
    }
    if let EncodedValue::Composite { ty, leaves } = val {
        if let Some(rt) = ty {
            let mat = materialize_leaves(val, rt)?;
            let mut subst = BTreeMap::new();
            for (suf, term) in mat {
                subst.insert(join_leaf(base, &suf), term);
            }
            return Ok(post.substitute_many(&subst));
        }
        let mut subst = BTreeMap::new();
        for (suf, term) in leaves {
            subst.insert(join_leaf(base, suf), term.clone());
        }
        return Ok(post.substitute_many(&subst));
    }
    let val_term = val.clone().into_scalar()?;
    Ok(post.substitute(base, &val_term))
}

fn decompose_field_access(expr: &HirExpr) -> Option<(&str, Vec<&str>)> {
    match &expr.kind {
        HirExprKind::Ident(root) => Some((root.as_str(), Vec::new())),
        HirExprKind::FieldAccess { object, field } => {
            let (root, mut fields) = decompose_field_access(object)?;
            fields.push(field.as_str());
            Some((root, fields))
        }
        _ => None,
    }
}

fn navigate_struct_field<'a>(rt: &'a ResolvedType, fields: &[&str]) -> Option<&'a ResolvedType> {
    let mut cur = rt;
    for fname in fields {
        let ResolvedType::Struct { fields: fs, .. } = cur else {
            return None;
        };
        cur = &fs.iter().find(|f| f.name == *fname)?.ty;
    }
    Some(cur)
}

fn has_control_flow(expr: &HirExpr) -> bool {
    match &expr.kind {
        HirExprKind::Try { .. } | HirExprKind::Match { .. } => true,
        HirExprKind::Unary { expr, .. } | HirExprKind::FieldAccess { object: expr, .. } => {
            has_control_flow(expr)
        }
        HirExprKind::Binary { left, right, .. }
        | HirExprKind::Index {
            object: left,
            index: right,
        }
        | HirExprKind::Range {
            start: left,
            end: right,
        } => has_control_flow(left) || has_control_flow(right),
        HirExprKind::Call { callee, args } => {
            has_control_flow(callee) || args.iter().any(has_control_flow)
        }
        HirExprKind::StructLit { fields, .. } => fields.iter().any(|f| has_control_flow(&f.value)),
        HirExprKind::ArrayLit(elems) => elems.iter().any(has_control_flow),
        HirExprKind::IntLit(_)
        | HirExprKind::FloatLit(_)
        | HirExprKind::BoolLit(_)
        | HirExprKind::StringLit(_)
        | HirExprKind::Ident(_)
        | HirExprKind::Path(_)
        | HirExprKind::Quantifier { .. } => false,
    }
}

fn collect_modified_vars(
    block: &HirBlock,
    inner_locals: &mut BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    for stmt in &block.stmts {
        match &stmt.kind {
            HirStmtKind::Let { name, value, .. } => {
                inner_locals.insert(name.clone());
                collect_modified_vars_in_expr(value, inner_locals, out);
            }
            HirStmtKind::Assign { target, value } => {
                match &target.kind {
                    HirExprKind::Ident(n) => {
                        if !inner_locals.contains(n) {
                            out.insert(n.clone());
                        }
                    }
                    HirExprKind::FieldAccess { .. } => {
                        if let Some((root, fields)) = decompose_field_access(target) {
                            let full = format!("{root}.{}", fields.join("."));
                            if !inner_locals.contains(root) && !inner_locals.contains(&full) {
                                out.insert(full);
                            }
                        }
                    }
                    HirExprKind::Index { object, .. } => {
                        if let HirExprKind::Ident(arr) = &object.kind {
                            if !inner_locals.contains(arr) {
                                out.insert(arr.clone());
                            }
                        }
                    }
                    _ => {}
                }
                collect_modified_vars_in_expr(value, inner_locals, out);
            }
            HirStmtKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                collect_modified_vars_in_expr(condition, inner_locals, out);
                let mut then_locals = inner_locals.clone();
                collect_modified_vars(then_branch, &mut then_locals, out);
                if let Some(els) = else_branch {
                    let mut else_locals = inner_locals.clone();
                    collect_modified_vars(els, &mut else_locals, out);
                }
            }
            HirStmtKind::While {
                condition, body, ..
            } => {
                collect_modified_vars_in_expr(condition, inner_locals, out);
                let mut body_locals = inner_locals.clone();
                collect_modified_vars(body, &mut body_locals, out);
            }
            HirStmtKind::For {
                binding,
                start,
                end,
                body,
                ..
            } => {
                collect_modified_vars_in_expr(start, inner_locals, out);
                collect_modified_vars_in_expr(end, inner_locals, out);
                let mut body_locals = inner_locals.clone();
                body_locals.insert(binding.clone());
                collect_modified_vars(body, &mut body_locals, out);
            }
            HirStmtKind::ParallelFor { body, .. } => {
                let mut body_locals = inner_locals.clone();
                collect_modified_vars(body, &mut body_locals, out);
            }
            HirStmtKind::Arena {
                name,
                capacity,
                body,
            } => {
                if let Some(cap) = capacity {
                    collect_modified_vars_in_expr(cap, inner_locals, out);
                }
                let mut body_locals = inner_locals.clone();
                body_locals.insert(name.clone());
                collect_modified_vars(body, &mut body_locals, out);
            }
            HirStmtKind::Return(Some(expr)) | HirStmtKind::Expr(expr) => {
                collect_modified_vars_in_expr(expr, inner_locals, out);
            }
            HirStmtKind::Return(None) => {}
        }
    }
}

fn collect_modified_vars_in_expr(
    expr: &HirExpr,
    inner_locals: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    match &expr.kind {
        HirExprKind::Match { scrutinee, arms } => {
            collect_modified_vars_in_expr(scrutinee, inner_locals, out);
            for arm in arms {
                let mut arm_locals = inner_locals.clone();
                if let PatternKind::Variant { bindings, .. } = &arm.pattern.kind {
                    for b in bindings {
                        if let PatternBindingKind::Ident(b_name) = &b.kind {
                            arm_locals.insert(b_name.clone());
                        }
                    }
                }
                match &arm.body {
                    HirMatchArmBody::Expr(e) => {
                        collect_modified_vars_in_expr(e, &arm_locals, out);
                    }
                    HirMatchArmBody::Block(b) => {
                        collect_modified_vars(b, &mut arm_locals, out);
                    }
                }
            }
        }
        HirExprKind::StructLit { fields, .. } => {
            for f in fields {
                collect_modified_vars_in_expr(&f.value, inner_locals, out);
            }
        }
        HirExprKind::Try { expr } => {
            collect_modified_vars_in_expr(expr, inner_locals, out);
        }
        HirExprKind::Call { callee, args } => {
            collect_modified_vars_in_expr(callee, inner_locals, out);
            for a in args {
                collect_modified_vars_in_expr(a, inner_locals, out);
            }
        }
        HirExprKind::Unary { expr, .. } | HirExprKind::FieldAccess { object: expr, .. } => {
            collect_modified_vars_in_expr(expr, inner_locals, out);
        }
        HirExprKind::Binary { left, right, .. } => {
            collect_modified_vars_in_expr(left, inner_locals, out);
            collect_modified_vars_in_expr(right, inner_locals, out);
        }
        HirExprKind::ArrayLit(elems) => {
            for e in elems {
                collect_modified_vars_in_expr(e, inner_locals, out);
            }
        }
        HirExprKind::Index { object, index } => {
            collect_modified_vars_in_expr(object, inner_locals, out);
            collect_modified_vars_in_expr(index, inner_locals, out);
        }
        HirExprKind::Range { start, end } => {
            collect_modified_vars_in_expr(start, inner_locals, out);
            collect_modified_vars_in_expr(end, inner_locals, out);
        }
        HirExprKind::Quantifier { domain, body, .. } => {
            collect_modified_vars_in_expr(domain, inner_locals, out);
            collect_modified_vars_in_expr(body, inner_locals, out);
        }
        HirExprKind::IntLit(_)
        | HirExprKind::FloatLit(_)
        | HirExprKind::BoolLit(_)
        | HirExprKind::StringLit(_)
        | HirExprKind::Ident(_)
        | HirExprKind::Path(_) => {}
    }
}
