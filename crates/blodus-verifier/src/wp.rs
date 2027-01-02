//! Cálculo de Precondición Más Débil (`wp`) con soporte de bucles `while`/`for`, arrays y `BoundsSite`.

use std::collections::{BTreeMap, BTreeSet};

use blodus_ast::Span;
use blodus_hir::{HirBlock, HirExpr, HirExprKind, HirMatchArmBody, HirStmt, HirStmtKind};

use crate::encode::{encode_expr, BoundsSite, CallSite, EncodeCtx, EncodeError};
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

/// Codifica una expresión y drena los `BoundsSite`s registrados por ella.
pub fn encode_expr_with_bounds(
    expr: &HirExpr,
    ectx: &mut EncodeCtx<'_>,
    allow_calls: bool,
) -> Result<(Term, Vec<CallSite>, Vec<BoundsSite>), EncodeError> {
    let mark = ectx.recorded_bounds.len();
    let (term, calls) = encode_expr(expr, ectx, allow_calls)?;
    let bounds = ectx
        .recorded_bounds
        .drain(mark..)
        .map(|p| p.into_bounds_site())
        .collect();
    Ok((term, calls, bounds))
}

/// Contexto del cálculo WP para una obligación dada.
pub struct WpCtx {
    /// Fórmula de postcondición aplicada en sentencias `return` (puede referenciar `Var("result")`).
    pub q_ret: Term,
    pub mode: CallMode,
    pub bounds_mode: BoundsMode,
    pub target: WpTarget,
    pub loop_counter: usize,
    pub havoc_counter: usize,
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
                let (val_term, calls, bounds) = encode_expr_with_bounds(value, ectx, true)?;
                let subst = post.substitute(name, &val_term);
                let q = self.wrap_calls(calls, subst);
                Ok(self.wrap_bounds(bounds, q))
            }
            HirStmtKind::Assign { target, value } => match &target.kind {
                HirExprKind::Ident(n) => {
                    let (val_term, calls, bounds) = encode_expr_with_bounds(value, ectx, true)?;
                    let subst = post.substitute(n, &val_term);
                    let q = self.wrap_calls(calls, subst);
                    Ok(self.wrap_bounds(bounds, q))
                }
                HirExprKind::FieldAccess { object, field } => {
                    let HirExprKind::Ident(base) = &object.kind else {
                        return Err(EncodeError::unsupported(
                            "Asignación a campo anidado no soportada",
                        ));
                    };
                    let target_name = format!("{base}.{field}");
                    let (val_term, calls, bounds) = encode_expr_with_bounds(value, ectx, true)?;
                    let subst = post.substitute(&target_name, &val_term);
                    let q = self.wrap_calls(calls, subst);
                    Ok(self.wrap_bounds(bounds, q))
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
                    let (val_term, val_calls, val_bounds) =
                        encode_expr_with_bounds(value, ectx, true)?;
                    let store_term = Term::Store(arr_t, idx_t, Box::new(val_term));
                    let mut q = post.substitute(arr_name, &store_term);
                    q = self.wrap_calls(val_calls, q);
                    q = self.wrap_calls(target_calls, q);
                    q = self.wrap_bounds(val_bounds, q);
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
            } => {
                let (cond_term, calls, bounds) = encode_expr_with_bounds(condition, ectx, true)?;
                let wp_then = self.wp_block(then_branch, post.clone(), ectx)?;
                let wp_else = match else_branch {
                    Some(els) => self.wp_block(els, post, ectx)?,
                    None => post,
                };
                let combined = Term::and(
                    Term::implies(cond_term.clone(), wp_then),
                    Term::implies(!cond_term, wp_else),
                );
                let q = self.wrap_calls(calls, combined);
                Ok(self.wrap_bounds(bounds, q))
            }
            HirStmtKind::Return(Some(expr)) => {
                let (ret_term, calls, bounds) = encode_expr_with_bounds(expr, ectx, true)?;
                let substituted = self.q_ret.substitute("result", &ret_term);
                let q = self.wrap_calls(calls, substituted);
                Ok(self.wrap_bounds(bounds, q))
            }
            HirStmtKind::Return(None) => Ok(self.q_ret.clone()),
            HirStmtKind::Expr(expr) => {
                let (_, calls, bounds) = encode_expr_with_bounds(expr, ectx, true)?;
                let q = self.wrap_calls(calls, post);
                Ok(self.wrap_bounds(bounds, q))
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

        // Check if start/end bounds or calls are the active AssertOnly target before entering loop.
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

        // Freeze `start`/`end` if any free variable inside them is modified in the loop body.
        let mut extra_freezes = Vec::new();
        let start_t = if start_t_raw.free_vars().iter().any(|v| mod_vars.contains(v)) {
            let fv = format!("for#start#{havoc_id}");
            ectx.sorts.insert(fv.clone(), Sort::Int);
            let ft = Term::Var(fv);
            extra_freezes.push(Term::eq(ft.clone(), start_t_raw.clone()));
            ft
        } else {
            start_t_raw.clone()
        };
        let end_t = if end_t_raw.free_vars().iter().any(|v| mod_vars.contains(v)) {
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

        // Implicit invariant: `start <= var && var <= max(start, end)`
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

        // For initiation, substitute `binding -> start_t_raw` without havocing `binding`.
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
        // Applies the implicit `binding = binding + 1` step (on pre-havoc variable names) for `for` loops.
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

        // Check if AssertOnly(bounds) targets condition, invariant, or decreases of this loop.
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

        let mut map = BTreeMap::new();
        let mut bounds_parts = Vec::new();

        for v in mod_vars {
            let fresh = format!("{v}#loop#{havoc_id}");
            let sort = ectx.lookup_var_sort(v).unwrap_or(Sort::Int);
            ectx.sorts.insert(fresh.clone(), sort.clone());
            let fresh_var = Term::Var(fresh);
            map.insert(v.clone(), fresh_var.clone());

            // Never re-assume narrow subrange bounds (e.g. `u8`) or `where` refinements
            // for mutated loop variables; `Let`/`Assign` do not discharge them, so loop
            // invariants must prove them explicitly. Only preserve slice length invariants
            // and closed enum domain constraints.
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

fn collect_modified_vars(
    block: &HirBlock,
    inner_locals: &mut BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    for stmt in &block.stmts {
        match &stmt.kind {
            HirStmtKind::Let { value, .. } => {
                inner_locals.insert(match &stmt.kind {
                    HirStmtKind::Let { name, .. } => name.clone(),
                    _ => unreachable!(),
                });
                collect_modified_vars_in_expr(value, inner_locals, out);
            }
            HirStmtKind::Assign { target, value } => {
                match &target.kind {
                    HirExprKind::Ident(n) => {
                        if !inner_locals.contains(n) {
                            out.insert(n.clone());
                        }
                    }
                    HirExprKind::FieldAccess { object, field } => {
                        if let HirExprKind::Ident(base) = &object.kind {
                            let full = format!("{base}.{field}");
                            if !inner_locals.contains(base) && !inner_locals.contains(&full) {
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
                then_branch,
                else_branch,
                ..
            } => {
                let mut then_locals = inner_locals.clone();
                collect_modified_vars(then_branch, &mut then_locals, out);
                if let Some(els) = else_branch {
                    let mut else_locals = inner_locals.clone();
                    collect_modified_vars(els, &mut else_locals, out);
                }
            }
            HirStmtKind::While { body, .. } => {
                let mut body_locals = inner_locals.clone();
                collect_modified_vars(body, &mut body_locals, out);
            }
            HirStmtKind::For { binding, body, .. } => {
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
                match &arm.body {
                    HirMatchArmBody::Expr(e) => {
                        collect_modified_vars_in_expr(e, inner_locals, out);
                    }
                    HirMatchArmBody::Block(b) => {
                        let mut arm_locals = inner_locals.clone();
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
        HirExprKind::Unary { expr, .. } => {
            collect_modified_vars_in_expr(expr, inner_locals, out);
        }
        HirExprKind::Binary { left, right, .. } => {
            collect_modified_vars_in_expr(left, inner_locals, out);
            collect_modified_vars_in_expr(right, inner_locals, out);
        }
        HirExprKind::FieldAccess { object, .. } => {
            collect_modified_vars_in_expr(object, inner_locals, out);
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
