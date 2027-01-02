//! Solver SMT exacto integrado en Rust puro para QF-LIA / QF-LRA + arrays + cuantificadores acotados.
//!
//! **Regla de solidez:**
//! - Solo devuelve `Unsat` cuando todas las ramas DNF son demostrablemente infactibles bajo
//!   QF-LIA/LRA, lectura-sobre-escritura, axiomas de congruencia de `select` e instanciaciones
//!   válidas de cuantificadores universales.
//! - Solo devuelve `Sat(model)` tras validar el modelo sobre la fórmula **original** con
//!   `Term::eval`.
//! - Cualquier no linealidad, cuantificador no resuelto, desbordamiento de `i128` o límite excedido
//!   devuelve `Unknown`.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use crate::rational::{gcd_u128, lcm_u128, Rational};
use crate::solver::{SatResult, SmtBackend, SmtQuery};
use crate::term::{eval_arith, eval_cmp, ArithOp, CmpOp, Model, QuantifierKind, Sort, Term, Value};

const MAX_DNF_LEAVES: usize = 512;
const MAX_SEARCH_STEPS: usize = 8192;
const MAX_FM_CONSTRAINTS: usize = 5000;
const MAX_BOUNDED_EXPANSION: i128 = 64;
const MAX_INSTANTIATIONS: usize = 48;
const MAX_ACKERMANN_SPLITS: usize = 16;

/// Solver exacto integrado (sin binarios externos ni C++).
#[derive(Clone, Copy, Debug, Default)]
pub struct BuiltinSolver;

impl SmtBackend for BuiltinSolver {
    fn name(&self) -> &'static str {
        "builtin-fm-exact"
    }

    fn check(&self, query: &SmtQuery) -> SatResult {
        let mut ext_sorts = query.sorts.clone();
        let preprocessed = preprocess(query.formula.clone(), &mut ext_sorts);
        let nnf = to_nnf(preprocessed, false);

        let mut solver = SearchCtx {
            original: &query.formula,
            orig_sorts: &query.sorts,
            ext_sorts,
            nl_map: BTreeMap::new(),
            select_map: BTreeMap::new(),
            select_records: BTreeMap::new(),
            skolem_counter: 0,
            forall_counter: 0,
            leaves_visited: 0,
            search_steps: 0,
            saw_unknown: None,
        };

        let mut branch = Branch::default();
        if let Some(model) = solver.search(vec![nnf], Vec::new(), &mut branch) {
            return SatResult::Sat(model);
        }
        if let Some(reason) = solver.saw_unknown {
            SatResult::Unknown(reason)
        } else {
            SatResult::Unsat
        }
    }
}

#[derive(Clone, Debug)]
struct ForAllItem {
    id: usize,
    var: String,
    start: Term,
    end: Term,
    body: Term,
}

#[derive(Clone, Debug)]
struct SelectRecord {
    arr_name: String,
    idx: Term,
    sort: Sort,
}

struct SearchCtx<'a> {
    original: &'a Term,
    orig_sorts: &'a BTreeMap<String, Sort>,
    ext_sorts: BTreeMap<String, Sort>,
    nl_map: BTreeMap<String, String>,
    select_map: BTreeMap<(String, String), String>,
    select_records: BTreeMap<String, SelectRecord>,
    skolem_counter: usize,
    forall_counter: usize,
    leaves_visited: usize,
    search_steps: usize,
    saw_unknown: Option<String>,
}

#[derive(Clone, Default)]
struct Branch {
    bools: BTreeMap<String, bool>,
    bool_selects: BTreeSet<String>,
    arith: Vec<(CmpOp, Term, Term)>,
    arith_dirty: bool,
    foralls: Vec<ForAllItem>,
    skolems: Vec<Term>,
    instantiated: BTreeSet<(usize, String)>,
    inst_count: usize,
    ack_splits: usize,
}

impl<'a> SearchCtx<'a> {
    fn check_search_budget(&mut self) -> bool {
        if self.leaves_visited > MAX_DNF_LEAVES || self.search_steps >= MAX_SEARCH_STEPS {
            self.saw_unknown
                .get_or_insert_with(|| "Límite de casos DNF excedido".to_string());
            return false;
        }
        true
    }

    fn search(
        &mut self,
        mut todo: Vec<Term>,
        mut deferred: Vec<Term>,
        branch: &mut Branch,
    ) -> Option<Model> {
        loop {
            while let Some(term) = todo.pop() {
                if !self.check_search_budget() {
                    return None;
                }
                self.search_steps += 1;

                match term {
                    Term::Bool(true) => continue,
                    Term::Bool(false) => return None,
                    Term::And(items) => {
                        for item in items.into_iter().rev() {
                            todo.push(item);
                        }
                    }
                    Term::Or(_) | Term::Cmp(CmpOp::Ne, _, _) | Term::Quantifier { .. } => {
                        deferred.push(term);
                    }
                    Term::Var(name) => {
                        if let Some(&prev) = branch.bools.get(&name) {
                            if !prev {
                                return None;
                            }
                        } else {
                            branch.bools.insert(name, true);
                        }
                    }
                    Term::Select(arr, idx) => {
                        let sel_var = self.abstract_select(&arr, &idx, Sort::Bool);
                        branch.bool_selects.insert(sel_var.clone());
                        if let Some(&prev) = branch.bools.get(&sel_var) {
                            if !prev {
                                return None;
                            }
                        } else {
                            branch.bools.insert(sel_var, true);
                        }
                    }
                    Term::Not(inner) => match *inner {
                        Term::Var(name) => {
                            if let Some(&prev) = branch.bools.get(&name) {
                                if prev {
                                    return None;
                                }
                            } else {
                                branch.bools.insert(name, false);
                            }
                        }
                        Term::Select(arr, idx) => {
                            let sel_var = self.abstract_select(&arr, &idx, Sort::Bool);
                            branch.bool_selects.insert(sel_var.clone());
                            if let Some(&prev) = branch.bools.get(&sel_var) {
                                if prev {
                                    return None;
                                }
                            } else {
                                branch.bools.insert(sel_var, false);
                            }
                        }
                        Term::Bool(b) => {
                            if b {
                                return None;
                            }
                        }
                        other => {
                            self.saw_unknown.get_or_insert_with(|| {
                                format!("Literal negado no esperado: {other:?}")
                            });
                            return None;
                        }
                    },
                    Term::Cmp(op, left, right) => {
                        branch.arith.push((op, *left, *right));
                        branch.arith_dirty = true;
                    }
                    other => {
                        self.saw_unknown.get_or_insert_with(|| {
                            format!("Construcción no soportada en DNF: {other:?}")
                        });
                        return None;
                    }
                }
            }

            if deferred.is_empty() {
                break;
            }

            if branch.arith_dirty && !branch.arith.is_empty() {
                if let Some(constraints) = self.build_branch_constraints(branch) {
                    if matches!(
                        solve_linear_system(constraints, &self.ext_sorts),
                        LinearResult::Unsat
                    ) {
                        return None;
                    }
                }
                branch.arith_dirty = false;
            }

            // Prefer non-branching `Exists` and `ForAll` before `Or` / `Ne`, and smaller `Or`s first.
            let next_idx = pick_next_deferred(&deferred);
            let term = deferred.remove(next_idx);
            if !self.check_search_budget() {
                return None;
            }
            self.search_steps += 1;

            match term {
                Term::Quantifier {
                    kind: QuantifierKind::Exists,
                    var,
                    start,
                    end,
                    body,
                } => {
                    let sk = format!("sk#{}", self.skolem_counter);
                    self.skolem_counter += 1;
                    self.ext_sorts.insert(sk.clone(), Sort::Int);
                    let sk_var = Term::Var(sk);
                    branch.skolems.push(sk_var.clone());
                    let inst = preprocess(body.substitute(&var, &sk_var), &mut self.ext_sorts);
                    todo.push(to_nnf(inst, false));
                    todo.push(Term::cmp(CmpOp::Lt, sk_var.clone(), *end));
                    todo.push(Term::cmp(CmpOp::Le, *start, sk_var));
                }
                Term::Quantifier {
                    kind: QuantifierKind::ForAll,
                    var,
                    start,
                    end,
                    body,
                } => {
                    let id = self.forall_counter;
                    self.forall_counter += 1;
                    branch.foralls.push(ForAllItem {
                        id,
                        var,
                        start: *start,
                        end: *end,
                        body: *body,
                    });
                }
                Term::Cmp(CmpOp::Ne, left, right) => {
                    if !self.check_search_budget() {
                        return None;
                    }
                    let mut b1 = branch.clone();
                    if let Some(m) = self.search(
                        vec![Term::Cmp(CmpOp::Lt, left.clone(), right.clone())],
                        deferred.clone(),
                        &mut b1,
                    ) {
                        return Some(m);
                    }
                    if !self.check_search_budget() {
                        return None;
                    }
                    let mut b2 = branch.clone();
                    return self.search(vec![Term::Cmp(CmpOp::Gt, left, right)], deferred, &mut b2);
                }
                Term::Or(items) => {
                    for item in items {
                        if !self.check_search_budget() {
                            return None;
                        }
                        let mut next_branch = branch.clone();
                        if let Some(model) =
                            self.search(vec![item], deferred.clone(), &mut next_branch)
                        {
                            return Some(model);
                        }
                    }
                    return None;
                }
                _ => unreachable!(),
            }
        }

        self.leaves_visited += 1;
        if !self.check_search_budget() {
            return None;
        }

        self.solve_leaf_and_expand(branch)
    }

    fn build_branch_constraints(&mut self, branch: &Branch) -> Option<Vec<Constraint>> {
        let mut dummy = BTreeSet::new();
        let mut constraints = Vec::with_capacity(branch.arith.len());
        for (op, left, right) in &branch.arith {
            let l_expr = self.linearize(left, &mut dummy)?;
            let r_expr = self.linearize(right, &mut dummy)?;
            let diff = l_expr.sub(&r_expr)?;
            let (kind, expr) = match op {
                CmpOp::Eq => (CKind::Eq, diff),
                CmpOp::Lt => (CKind::Lt, diff),
                CmpOp::Le => (CKind::Le, diff),
                CmpOp::Gt => (CKind::Lt, diff.neg()?),
                CmpOp::Ge => (CKind::Le, diff.neg()?),
                CmpOp::Ne => return None,
            };
            constraints.push(Constraint { expr, kind });
        }
        Some(constraints)
    }

    fn solve_leaf_and_expand(&mut self, branch: &mut Branch) -> Option<Model> {
        let mut leaf_selects: BTreeSet<String> = branch.bool_selects.clone();
        let mut constraints = Vec::new();
        for (op, left, right) in &branch.arith {
            let Some(l_expr) = self.linearize(left, &mut leaf_selects) else {
                self.saw_unknown
                    .get_or_insert_with(|| "Desbordamiento al linealizar término".to_string());
                return None;
            };
            let Some(r_expr) = self.linearize(right, &mut leaf_selects) else {
                self.saw_unknown
                    .get_or_insert_with(|| "Desbordamiento al linealizar término".to_string());
                return None;
            };
            let Some(diff) = l_expr.sub(&r_expr) else {
                self.saw_unknown
                    .get_or_insert_with(|| "Desbordamiento en resta lineal".to_string());
                return None;
            };

            let (kind, expr) = match op {
                CmpOp::Eq => (CKind::Eq, diff),
                CmpOp::Lt => (CKind::Lt, diff),
                CmpOp::Le => (CKind::Le, diff),
                CmpOp::Gt => {
                    let Some(neg) = diff.neg() else {
                        self.saw_unknown
                            .get_or_insert_with(|| "Desbordamiento al negar expresión".to_string());
                        return None;
                    };
                    (CKind::Lt, neg)
                }
                CmpOp::Ge => {
                    let Some(neg) = diff.neg() else {
                        self.saw_unknown
                            .get_or_insert_with(|| "Desbordamiento al negar expresión".to_string());
                        return None;
                    };
                    (CKind::Le, neg)
                }
                CmpOp::Ne => {
                    self.saw_unknown
                        .get_or_insert_with(|| "Desigualdad != inesperada".to_string());
                    return None;
                }
            };

            constraints.push(Constraint { expr, kind });
        }

        let mut model = match solve_linear_system(constraints.clone(), &self.ext_sorts) {
            LinearResult::Sat(m) => m,
            LinearResult::Unsat => return None,
            LinearResult::Unknown(r) => {
                self.saw_unknown.get_or_insert(r);
                return None;
            }
        };

        for (name, &val) in &branch.bools {
            model.insert(name.clone(), Value::Bool(val));
        }

        // Lazy Ackermann congruence closure on `select(arr, idx)` pairs in this leaf.
        if branch.ack_splits < MAX_ACKERMANN_SPLITS {
            if let Some(split_formula) = self.find_ackermann_conflict(&leaf_selects, &model) {
                branch.ack_splits += 1;
                let nnf_split = to_nnf(preprocess(split_formula, &mut self.ext_sorts), false);
                return self.search(vec![nnf_split], Vec::new(), branch);
            }
        }

        // Filter out `forall` whose range `start >= end` is implied empty by this branch.
        let mut active_foralls = Vec::new();
        for fa in &branch.foralls {
            if !self.is_range_implied_empty(&constraints, &fa.start, &fa.end) {
                active_foralls.push(fa.clone());
            }
        }

        // Tier 1 quantifier instantiation: Skolem witnesses and `select` indices.
        if !active_foralls.is_empty() && branch.inst_count < MAX_INSTANTIATIONS {
            let candidates = self.collect_tier1_candidates(branch, &leaf_selects, &active_foralls);
            for fa in &active_foralls {
                for cand in &candidates {
                    let cand_key = cand.to_smtlib(&self.ext_sorts);
                    if branch.instantiated.contains(&(fa.id, cand_key.clone())) {
                        continue;
                    }
                    branch.instantiated.insert((fa.id, cand_key));
                    branch.inst_count += 1;
                    let inst = self.instantiate_forall(fa, cand);
                    return self.search(vec![inst], Vec::new(), branch);
                }
            }
        }

        // Complete missing variables and concrete array entries in `model`.
        self.complete_model(&mut model, &leaf_selects);

        // Always validate against the exact original formula.
        if let Some(Value::Bool(true)) = self.original.eval(&model) {
            let cleaned: Model = model
                .into_iter()
                .filter(|(k, _)| {
                    !k.starts_with("nl#") && !k.starts_with("sk#") && !k.starts_with("sel#")
                })
                .collect();
            return Some(cleaned);
        }

        // Tier 2 fallback for counterexamples when bounded `forall` assumptions need witnesses.
        if !active_foralls.is_empty() && branch.inst_count < MAX_INSTANTIATIONS {
            for fa in &active_foralls {
                for offset in 0..4_i128 {
                    let cand = if offset == 0 {
                        fa.start.clone()
                    } else {
                        Term::arith(ArithOp::Add, fa.start.clone(), Term::Int(offset))
                    };
                    let cand_key = cand.to_smtlib(&self.ext_sorts);
                    if branch.instantiated.contains(&(fa.id, cand_key.clone())) {
                        continue;
                    }
                    branch.instantiated.insert((fa.id, cand_key));
                    branch.inst_count += 1;
                    let inst = self.instantiate_forall(fa, &cand);
                    return self.search(vec![inst], Vec::new(), branch);
                }
            }
        }

        let reason = if !active_foralls.is_empty() {
            "Cuantificador universal no resuelto (se requiere Z3 o rango acotado)".to_string()
        } else {
            "Modelo espurio o aritmética no lineal (se requiere Z3 para demostrarlo)".to_string()
        };
        self.saw_unknown.get_or_insert(reason);
        None
    }

    fn instantiate_forall(&mut self, fa: &ForAllItem, cand: &Term) -> Term {
        let guard = Term::and(
            Term::cmp(CmpOp::Le, fa.start.clone(), cand.clone()),
            Term::cmp(CmpOp::Lt, cand.clone(), fa.end.clone()),
        );
        let body_sub = fa.body.substitute(&fa.var, cand);
        let imp = Term::implies(guard, body_sub);
        to_nnf(preprocess(imp, &mut self.ext_sorts), false)
    }

    fn is_range_implied_empty(
        &mut self,
        constraints: &[Constraint],
        start: &Term,
        end: &Term,
    ) -> bool {
        let mut dummy = BTreeSet::new();
        let Some(ls) = self.linearize(start, &mut dummy) else {
            return false;
        };
        let Some(le) = self.linearize(end, &mut dummy) else {
            return false;
        };
        let Some(diff) = ls.sub(&le) else {
            return false;
        };
        let mut check = constraints.to_vec();
        check.push(Constraint {
            expr: diff,
            kind: CKind::Lt,
        });
        matches!(
            solve_linear_system(check, &self.ext_sorts),
            LinearResult::Unsat
        )
    }

    fn collect_tier1_candidates(
        &self,
        branch: &Branch,
        leaf_selects: &BTreeSet<String>,
        foralls: &[ForAllItem],
    ) -> Vec<Term> {
        let mut out = Vec::new();
        let mut seen = BTreeSet::new();
        let mut push_cand = |t: Term| {
            let key = t.to_smtlib(&self.ext_sorts);
            if seen.insert(key) {
                out.push(t);
            }
        };

        for sk in &branch.skolems {
            push_cand(sk.clone());
        }
        for sel_var in leaf_selects {
            if let Some(rec) = self.select_records.get(sel_var) {
                push_cand(rec.idx.clone());
            }
        }
        for fa in foralls {
            push_cand(fa.start.clone());
        }
        out
    }

    fn find_ackermann_conflict(
        &self,
        leaf_selects: &BTreeSet<String>,
        model: &Model,
    ) -> Option<Term> {
        let mut by_arr: BTreeMap<&str, Vec<(&str, &SelectRecord)>> = BTreeMap::new();
        for sel_var in leaf_selects {
            if let Some(rec) = self.select_records.get(sel_var) {
                by_arr
                    .entry(rec.arr_name.as_str())
                    .or_default()
                    .push((sel_var.as_str(), rec));
            }
        }

        for (_arr, entries) in by_arr {
            for i in 0..entries.len() {
                for j in (i + 1)..entries.len() {
                    let (v1, r1) = entries[i];
                    let (v2, r2) = entries[j];
                    let Some(iv1) = r1.idx.eval(model) else {
                        continue;
                    };
                    let Some(iv2) = r2.idx.eval(model) else {
                        continue;
                    };
                    if iv1 != iv2 {
                        continue;
                    }
                    let val1 = model.get(v1).copied();
                    let val2 = model.get(v2).copied();
                    if val1.is_some() && val2.is_some() && val1 != val2 {
                        let eq_vals = if matches!(r1.sort, Sort::Bool) {
                            Term::or(
                                Term::and(Term::Var(v1.to_string()), Term::Var(v2.to_string())),
                                Term::and(
                                    Term::Not(Box::new(Term::Var(v1.to_string()))),
                                    Term::Not(Box::new(Term::Var(v2.to_string()))),
                                ),
                            )
                        } else {
                            Term::cmp(
                                CmpOp::Eq,
                                Term::Var(v1.to_string()),
                                Term::Var(v2.to_string()),
                            )
                        };
                        return Some(Term::or_all([
                            Term::cmp(CmpOp::Lt, r1.idx.clone(), r2.idx.clone()),
                            Term::cmp(CmpOp::Gt, r1.idx.clone(), r2.idx.clone()),
                            eq_vals,
                        ]));
                    }
                }
            }
        }
        None
    }

    fn complete_model(&self, model: &mut Model, leaf_selects: &BTreeSet<String>) {
        // Populate concrete `{arr}@{idx}` entries from `select_records`.
        for sel_var in leaf_selects {
            if let Some(rec) = self.select_records.get(sel_var) {
                if let (Some(Value::Int(idx_val)), Some(&elem_val)) =
                    (rec.idx.eval(model), model.get(sel_var))
                {
                    model
                        .entry(format!("{}@{idx_val}", rec.arr_name))
                        .or_insert(elem_val);
                }
            }
        }

        // Complete missing original free variables and array lengths.
        let mut all_vars = self.original.free_vars();
        for name in self.orig_sorts.keys() {
            if !name.contains('#') {
                all_vars.insert(name.clone());
            }
        }
        for name in all_vars {
            let sort = self.orig_sorts.get(&name).unwrap_or(&Sort::Int);
            if matches!(sort, Sort::Array(_)) {
                let len_key = format!("{name}.len");
                model.entry(len_key).or_insert(Value::Int(0));
                continue;
            }
            if let std::collections::btree_map::Entry::Vacant(e) = model.entry(name) {
                let default = match sort {
                    Sort::Bool => Value::Bool(false),
                    Sort::Real => Value::Real(Rational::zero()),
                    Sort::Int | Sort::Enum(_) | Sort::Array(_) => Value::Int(0),
                };
                e.insert(default);
            }
        }
    }

    fn linearize(&mut self, term: &Term, leaf_selects: &mut BTreeSet<String>) -> Option<LinExpr> {
        match term {
            Term::Int(v) => Some(LinExpr::constant(Rational::from_int(*v))),
            Term::Real(r) => Some(LinExpr::constant(*r)),
            Term::Var(name) => Some(LinExpr::var(name.clone(), Rational::one())),
            Term::Neg(inner) => self.linearize(inner, leaf_selects)?.neg(),
            Term::Arith(ArithOp::Add, a, b) => {
                let la = self.linearize(a, leaf_selects)?;
                let lb = self.linearize(b, leaf_selects)?;
                la.add(&lb)
            }
            Term::Arith(ArithOp::Sub, a, b) => {
                let la = self.linearize(a, leaf_selects)?;
                let lb = self.linearize(b, leaf_selects)?;
                la.sub(&lb)
            }
            Term::Arith(ArithOp::Mul, a, b) => {
                let la = self.linearize(a, leaf_selects)?;
                let lb = self.linearize(b, leaf_selects)?;
                if let Some(c) = la.as_constant() {
                    lb.scale(&c)
                } else if let Some(c) = lb.as_constant() {
                    la.scale(&c)
                } else {
                    Some(self.abstract_nonlinear(term))
                }
            }
            Term::Arith(ArithOp::Div, a, b) => {
                let is_real = matches!(term.infer_sort(&self.ext_sorts), Sort::Real);
                if is_real {
                    let la = self.linearize(a, leaf_selects)?;
                    let lb = self.linearize(b, leaf_selects)?;
                    if let Some(c) = lb.as_constant() {
                        if !c.is_zero() {
                            let inv = Rational::one().checked_div(&c)?;
                            return la.scale(&inv);
                        }
                    }
                }
                Some(self.abstract_nonlinear(term))
            }
            Term::Select(arr, idx) => {
                let elem_sort = term.infer_sort(&self.ext_sorts);
                let norm_idx = self.normalize_selects_in_term(idx, leaf_selects);
                let sel_var = self.abstract_select(arr, &norm_idx, elem_sort);
                if self.select_records.contains_key(&sel_var) {
                    leaf_selects.insert(sel_var.clone());
                }
                Some(LinExpr::var(sel_var, Rational::one()))
            }
            Term::Arith(ArithOp::Mod, _, _) => Some(self.abstract_nonlinear(term)),
            _ => Some(self.abstract_nonlinear(term)),
        }
    }

    fn normalize_selects_in_term(
        &mut self,
        term: &Term,
        leaf_selects: &mut BTreeSet<String>,
    ) -> Term {
        match term {
            Term::Select(arr, idx) => {
                let elem_sort = term.infer_sort(&self.ext_sorts);
                let norm_idx = self.normalize_selects_in_term(idx, leaf_selects);
                let sel_var = self.abstract_select(arr, &norm_idx, elem_sort);
                if self.select_records.contains_key(&sel_var) {
                    leaf_selects.insert(sel_var.clone());
                }
                Term::Var(sel_var)
            }
            Term::Neg(inner) => Term::Neg(Box::new(
                self.normalize_selects_in_term(inner, leaf_selects),
            )),
            Term::Arith(op, a, b) => Term::Arith(
                *op,
                Box::new(self.normalize_selects_in_term(a, leaf_selects)),
                Box::new(self.normalize_selects_in_term(b, leaf_selects)),
            ),
            Term::Ite(c, t, e) => Term::Ite(
                Box::new(self.normalize_selects_in_term(c, leaf_selects)),
                Box::new(self.normalize_selects_in_term(t, leaf_selects)),
                Box::new(self.normalize_selects_in_term(e, leaf_selects)),
            ),
            other => other.clone(),
        }
    }

    fn abstract_select(&mut self, arr: &Term, idx: &Term, elem_sort: Sort) -> String {
        if let Term::Var(arr_name) = arr {
            let idx_key = idx.to_smtlib(&self.ext_sorts);
            let key = (arr_name.clone(), idx_key);
            if let Some(existing) = self.select_map.get(&key) {
                return existing.clone();
            }
            let fresh = format!("sel#{}", self.select_map.len());
            self.select_map.insert(key, fresh.clone());
            self.ext_sorts.insert(fresh.clone(), elem_sort.clone());
            self.select_records.insert(
                fresh.clone(),
                SelectRecord {
                    arr_name: arr_name.clone(),
                    idx: idx.clone(),
                    sort: elem_sort,
                },
            );
            fresh
        } else {
            let whole = Term::Select(Box::new(arr.clone()), Box::new(idx.clone()));
            let key = whole.to_smtlib(&self.ext_sorts);
            if let Some(existing) = self.nl_map.get(&key) {
                return existing.clone();
            }
            let fresh = format!("nl#{}", self.nl_map.len());
            self.nl_map.insert(key, fresh.clone());
            self.ext_sorts.insert(fresh.clone(), elem_sort);
            fresh
        }
    }

    fn abstract_nonlinear(&mut self, term: &Term) -> LinExpr {
        let key = term.to_smtlib(&self.ext_sorts);
        if let Some(existing) = self.nl_map.get(&key) {
            return LinExpr::var(existing.clone(), Rational::one());
        }
        let fresh = format!("nl#{}", self.nl_map.len());
        let sort = term.infer_sort(&self.ext_sorts);
        self.nl_map.insert(key, fresh.clone());
        self.ext_sorts.insert(fresh.clone(), sort);
        LinExpr::var(fresh, Rational::one())
    }
}

fn pick_next_deferred(deferred: &[Term]) -> usize {
    let mut best_idx = 0;
    let mut best_rank = usize::MAX;
    for (i, t) in deferred.iter().enumerate() {
        let rank = match t {
            Term::Quantifier { .. } => 0,
            Term::Cmp(CmpOp::Ne, _, _) => 2,
            Term::Or(items) => 2 + items.len(),
            _ => 1,
        };
        if rank < best_rank {
            best_rank = rank;
            best_idx = i;
            if rank == 0 {
                break;
            }
        }
    }
    best_idx
}

// -----------------------------------------------------------------------------
// Preprocesamiento: ArrayLen, Read-over-Write, Implies, Ite, Cuantificadores acotados y NNF
// -----------------------------------------------------------------------------

fn preprocess(term: Term, sorts: &mut BTreeMap<String, Sort>) -> Term {
    match term {
        Term::Implies(a, b) => {
            let pa = preprocess(*a, sorts);
            let pb = preprocess(*b, sorts);
            Term::or(!pa, pb)
        }
        Term::Not(inner) => match *inner {
            Term::Bool(b) => Term::Bool(!b),
            Term::Not(x) => preprocess(*x, sorts),
            Term::And(items) => {
                let negs: Vec<Term> = items.into_iter().map(|t| !t).collect();
                preprocess(Term::or_all(negs), sorts)
            }
            Term::Or(items) => {
                let negs: Vec<Term> = items.into_iter().map(|t| !t).collect();
                preprocess(Term::and_all(negs), sorts)
            }
            Term::Implies(a, b) => preprocess(Term::and(*a, !*b), sorts),
            Term::Cmp(op, a, b) => preprocess(Term::Cmp(op.negate(), a, b), sorts),
            other => {
                let p = preprocess(other, sorts);
                match p {
                    Term::Bool(b) => Term::Bool(!b),
                    Term::Not(x) => *x,
                    Term::And(items) => {
                        let negs: Vec<Term> = items.into_iter().map(|t| !t).collect();
                        preprocess(Term::or_all(negs), sorts)
                    }
                    Term::Or(items) => {
                        let negs: Vec<Term> = items.into_iter().map(|t| !t).collect();
                        preprocess(Term::and_all(negs), sorts)
                    }
                    Term::Cmp(op, a, b) => Term::Cmp(op.negate(), a, b),
                    p_other => !p_other,
                }
            }
        },
        Term::And(items) => {
            let mut processed: Vec<Term> =
                items.into_iter().map(|t| preprocess(t, sorts)).collect();
            let mut const_map: BTreeMap<String, Term> = BTreeMap::new();
            for item in &processed {
                if let Term::Cmp(CmpOp::Eq, a, b) = item {
                    match (a.as_ref(), b.as_ref()) {
                        (Term::Var(v), Term::Int(n)) | (Term::Int(n), Term::Var(v)) => {
                            if let Some(Term::Int(prev)) = const_map.get(v) {
                                if prev != n {
                                    return Term::Bool(false);
                                }
                            } else {
                                const_map.insert(v.clone(), Term::Int(*n));
                            }
                        }
                        _ => {}
                    }
                }
            }
            if !const_map.is_empty() {
                processed = processed
                    .into_iter()
                    .map(|item| {
                        let keep_eq = matches!(
                            &item,
                            Term::Cmp(CmpOp::Eq, a, b)
                                if matches!((a.as_ref(), b.as_ref()), (Term::Var(_), Term::Int(_)) | (Term::Int(_), Term::Var(_)))
                        );
                        if keep_eq {
                            item
                        } else {
                            let sub = item.substitute_many(&const_map);
                            if sub != item {
                                preprocess(sub, sorts)
                            } else {
                                item
                            }
                        }
                    })
                    .collect();
            }
            Term::and_all(processed)
        }
        Term::Or(items) => Term::or_all(items.into_iter().map(|t| preprocess(t, sorts))),
        Term::Neg(inner) => {
            let pi = preprocess(*inner, sorts);
            match pi {
                Term::Int(v) => v
                    .checked_neg()
                    .map(Term::Int)
                    .unwrap_or_else(|| Term::Neg(Box::new(Term::Int(v)))),
                other => Term::Neg(Box::new(other)),
            }
        }
        Term::Arith(op, a, b) => {
            let pa = preprocess(*a, sorts);
            let pb = preprocess(*b, sorts);
            if let (Term::Int(x), Term::Int(y)) = (&pa, &pb) {
                if let Some(Value::Int(res)) = eval_arith(op, Value::Int(*x), Value::Int(*y)) {
                    return Term::Int(res);
                }
            }
            Term::Arith(op, Box::new(pa), Box::new(pb))
        }
        Term::ArrayLen(arr) => {
            let pa = preprocess(*arr, sorts);
            simplify_array_len(pa, sorts)
        }
        Term::Store(arr, idx, val) => Term::Store(
            Box::new(preprocess(*arr, sorts)),
            Box::new(preprocess(*idx, sorts)),
            Box::new(preprocess(*val, sorts)),
        ),
        Term::Select(arr, idx) => {
            let pa = preprocess(*arr, sorts);
            let pi = preprocess(*idx, sorts);
            simplify_select(pa, pi, sorts)
        }
        Term::Quantifier {
            kind,
            var,
            start,
            end,
            body,
        } => {
            let ps = preprocess(*start, sorts);
            let pe = preprocess(*end, sorts);
            let prev = sorts.insert(var.clone(), Sort::Int);
            let pb = preprocess(*body, sorts);
            match prev {
                Some(old) => {
                    sorts.insert(var.clone(), old);
                }
                None => {
                    sorts.remove(&var);
                }
            }

            if let Some(len) = const_range_len(&ps, &pe) {
                if len <= 0 {
                    return Term::Bool(kind == QuantifierKind::ForAll);
                }
                if len <= MAX_BOUNDED_EXPANSION {
                    let mut expanded = Vec::with_capacity(len as usize);
                    for off in 0..len {
                        let idx_term = if off == 0 {
                            ps.clone()
                        } else {
                            Term::arith(ArithOp::Add, ps.clone(), Term::Int(off))
                        };
                        let inst = preprocess(pb.substitute(&var, &idx_term), sorts);
                        expanded.push(inst);
                    }
                    return match kind {
                        QuantifierKind::ForAll => Term::and_all(expanded),
                        QuantifierKind::Exists => Term::or_all(expanded),
                    };
                }
            }

            Term::Quantifier {
                kind,
                var,
                start: Box::new(ps),
                end: Box::new(pe),
                body: Box::new(pb),
            }
        }
        Term::Cmp(op, a, b) => {
            let pa = preprocess(*a, sorts);
            let pb = preprocess(*b, sorts);
            if let (Term::Int(x), Term::Int(y)) = (&pa, &pb) {
                if let Some(Value::Bool(res)) = eval_cmp(op, Value::Int(*x), Value::Int(*y)) {
                    return Term::Bool(res);
                }
            }
            let sa = pa.infer_sort(sorts);
            let sb = pb.infer_sort(sorts);
            if matches!(sa, Sort::Bool) || matches!(sb, Sort::Bool) {
                return match op {
                    CmpOp::Eq => Term::Or(vec![
                        Term::And(vec![pa.clone(), pb.clone()]),
                        Term::And(vec![Term::Not(Box::new(pa)), Term::Not(Box::new(pb))]),
                    ]),
                    CmpOp::Ne => Term::Or(vec![
                        Term::And(vec![pa.clone(), Term::Not(Box::new(pb.clone()))]),
                        Term::And(vec![Term::Not(Box::new(pa)), pb]),
                    ]),
                    _ => Term::Cmp(op, Box::new(pa), Box::new(pb)),
                };
            }
            if let Some((cond, t_br, e_br)) = lift_first_ite(&pa, &pb, op) {
                let pc = preprocess(cond, sorts);
                let pt = preprocess(t_br, sorts);
                let pe = preprocess(e_br, sorts);
                Term::Or(vec![
                    Term::And(vec![pc.clone(), pt]),
                    Term::And(vec![Term::Not(Box::new(pc)), pe]),
                ])
            } else {
                Term::Cmp(op, Box::new(pa), Box::new(pb))
            }
        }
        Term::Ite(c, t, e) => {
            let pc = preprocess(*c, sorts);
            if let Term::Bool(b) = pc {
                return if b {
                    preprocess(*t, sorts)
                } else {
                    preprocess(*e, sorts)
                };
            }
            let pt = preprocess(*t, sorts);
            let pe = preprocess(*e, sorts);
            if matches!(pt.infer_sort(sorts), Sort::Bool)
                || matches!(pe.infer_sort(sorts), Sort::Bool)
            {
                Term::Or(vec![
                    Term::And(vec![pc.clone(), pt]),
                    Term::And(vec![Term::Not(Box::new(pc)), pe]),
                ])
            } else {
                Term::Ite(Box::new(pc), Box::new(pt), Box::new(pe))
            }
        }
        other => other,
    }
}

fn simplify_array_len(arr: Term, sorts: &mut BTreeMap<String, Sort>) -> Term {
    match arr {
        Term::Var(name) => {
            let len_var = format!("{name}.len");
            sorts.entry(len_var.clone()).or_insert(Sort::Int);
            Term::Var(len_var)
        }
        Term::Store(base, _, _) => simplify_array_len(*base, sorts),
        Term::Ite(c, t, e) => Term::Ite(
            c,
            Box::new(simplify_array_len(*t, sorts)),
            Box::new(simplify_array_len(*e, sorts)),
        ),
        other => Term::ArrayLen(Box::new(other)),
    }
}

fn simplify_select(arr: Term, idx: Term, sorts: &mut BTreeMap<String, Sort>) -> Term {
    match arr {
        Term::Store(base, k, v) => {
            if *k == idx {
                return *v;
            }
            if let (Term::Int(a), Term::Int(b)) = (&*k, &idx) {
                if a != b {
                    return simplify_select(*base, idx, sorts);
                }
            }
            let else_branch = simplify_select(*base, idx.clone(), sorts);
            let cond = preprocess(Term::eq(*k, idx), sorts);
            if matches!(v.infer_sort(sorts), Sort::Bool)
                || matches!(else_branch.infer_sort(sorts), Sort::Bool)
            {
                Term::Or(vec![
                    Term::And(vec![cond.clone(), *v]),
                    Term::And(vec![Term::Not(Box::new(cond)), else_branch]),
                ])
            } else {
                Term::Ite(Box::new(cond), v, Box::new(else_branch))
            }
        }
        Term::Ite(c, t, e) => {
            let st = simplify_select(*t, idx.clone(), sorts);
            let se = simplify_select(*e, idx, sorts);
            if matches!(st.infer_sort(sorts), Sort::Bool)
                || matches!(se.infer_sort(sorts), Sort::Bool)
            {
                Term::Or(vec![
                    Term::And(vec![*c.clone(), st]),
                    Term::And(vec![Term::Not(c), se]),
                ])
            } else {
                Term::Ite(c, Box::new(st), Box::new(se))
            }
        }
        other => Term::Select(Box::new(other), Box::new(idx)),
    }
}

fn const_range_len(start: &Term, end: &Term) -> Option<i128> {
    let ls = pure_linear(start)?;
    let le = pure_linear(end)?;
    let diff = le.sub(&ls)?;
    let c = diff.as_constant()?;
    c.is_integer().then_some(c.num())
}

fn pure_linear(term: &Term) -> Option<LinExpr> {
    match term {
        Term::Int(v) => Some(LinExpr::constant(Rational::from_int(*v))),
        Term::Var(name) => Some(LinExpr::var(name.clone(), Rational::one())),
        Term::Neg(inner) => pure_linear(inner)?.neg(),
        Term::Arith(ArithOp::Add, a, b) => pure_linear(a)?.add(&pure_linear(b)?),
        Term::Arith(ArithOp::Sub, a, b) => pure_linear(a)?.sub(&pure_linear(b)?),
        Term::Arith(ArithOp::Mul, a, b) => {
            let la = pure_linear(a)?;
            let lb = pure_linear(b)?;
            if let Some(c) = la.as_constant() {
                lb.scale(&c)
            } else if let Some(c) = lb.as_constant() {
                la.scale(&c)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn lift_first_ite(left: &Term, right: &Term, op: CmpOp) -> Option<(Term, Term, Term)> {
    if let Some((cond, t_l, e_l)) = split_ite(left) {
        return Some((
            cond,
            Term::Cmp(op, Box::new(t_l), Box::new(right.clone())),
            Term::Cmp(op, Box::new(e_l), Box::new(right.clone())),
        ));
    }
    if let Some((cond, t_r, e_r)) = split_ite(right) {
        return Some((
            cond,
            Term::Cmp(op, Box::new(left.clone()), Box::new(t_r)),
            Term::Cmp(op, Box::new(left.clone()), Box::new(e_r)),
        ));
    }
    None
}

fn split_ite(term: &Term) -> Option<(Term, Term, Term)> {
    match term {
        Term::Ite(c, t, e) => Some((c.as_ref().clone(), t.as_ref().clone(), e.as_ref().clone())),
        Term::Neg(inner) => {
            let (c, t, e) = split_ite(inner)?;
            Some((c, Term::Neg(Box::new(t)), Term::Neg(Box::new(e))))
        }
        Term::Arith(op, a, b) => {
            if let Some((c, ta, ea)) = split_ite(a) {
                return Some((
                    c,
                    Term::Arith(*op, Box::new(ta), b.clone()),
                    Term::Arith(*op, Box::new(ea), b.clone()),
                ));
            }
            if let Some((c, tb, eb)) = split_ite(b) {
                return Some((
                    c,
                    Term::Arith(*op, a.clone(), Box::new(tb)),
                    Term::Arith(*op, a.clone(), Box::new(eb)),
                ));
            }
            None
        }
        Term::Select(arr, idx) => {
            if let Some((c, ti, ei)) = split_ite(idx) {
                return Some((
                    c,
                    Term::Select(arr.clone(), Box::new(ti)),
                    Term::Select(arr.clone(), Box::new(ei)),
                ));
            }
            None
        }
        _ => None,
    }
}

fn to_nnf(term: Term, negated: bool) -> Term {
    match term {
        Term::Bool(b) => Term::Bool(if negated { !b } else { b }),
        Term::Not(inner) => to_nnf(*inner, !negated),
        Term::And(items) => {
            let converted: Vec<_> = items.into_iter().map(|t| to_nnf(t, negated)).collect();
            if negated {
                Term::Or(converted)
            } else {
                Term::And(converted)
            }
        }
        Term::Or(items) => {
            let converted: Vec<_> = items.into_iter().map(|t| to_nnf(t, negated)).collect();
            if negated {
                Term::And(converted)
            } else {
                Term::Or(converted)
            }
        }
        Term::Cmp(op, a, b) => {
            let final_op = if negated { op.negate() } else { op };
            Term::Cmp(final_op, a, b)
        }
        Term::Quantifier {
            kind,
            var,
            start,
            end,
            body,
        } => {
            let new_kind = if negated {
                match kind {
                    QuantifierKind::ForAll => QuantifierKind::Exists,
                    QuantifierKind::Exists => QuantifierKind::ForAll,
                }
            } else {
                kind
            };
            Term::Quantifier {
                kind: new_kind,
                var,
                start,
                end,
                body: Box::new(to_nnf(*body, negated)),
            }
        }
        other => {
            if negated {
                Term::Not(Box::new(other))
            } else {
                other
            }
        }
    }
}

// -----------------------------------------------------------------------------
// Expresiones lineales, endurecimiento entero y Fourier–Motzkin
// -----------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct LinExpr {
    /// Coeficientes no nulos ordenados por nombre de variable.
    coeffs: BTreeMap<String, Rational>,
    /// Término constante `k`.
    k: Rational,
}

impl LinExpr {
    fn constant(k: Rational) -> Self {
        Self {
            coeffs: BTreeMap::new(),
            k,
        }
    }

    fn var(name: String, coeff: Rational) -> Self {
        let mut coeffs = BTreeMap::new();
        if !coeff.is_zero() {
            coeffs.insert(name, coeff);
        }
        Self {
            coeffs,
            k: Rational::zero(),
        }
    }

    fn as_constant(&self) -> Option<Rational> {
        self.coeffs.is_empty().then_some(self.k)
    }

    fn neg(&self) -> Option<Self> {
        let mut coeffs = BTreeMap::new();
        for (name, c) in &self.coeffs {
            coeffs.insert(name.clone(), c.checked_neg()?);
        }
        Some(Self {
            coeffs,
            k: self.k.checked_neg()?,
        })
    }

    fn add(&self, other: &Self) -> Option<Self> {
        let mut coeffs = self.coeffs.clone();
        for (name, c) in &other.coeffs {
            let new_c = match coeffs.get(name) {
                Some(prev) => prev.checked_add(c)?,
                None => *c,
            };
            if new_c.is_zero() {
                coeffs.remove(name);
            } else {
                coeffs.insert(name.clone(), new_c);
            }
        }
        Some(Self {
            coeffs,
            k: self.k.checked_add(&other.k)?,
        })
    }

    fn sub(&self, other: &Self) -> Option<Self> {
        self.add(&other.neg()?)
    }

    fn scale(&self, factor: &Rational) -> Option<Self> {
        if factor.is_zero() {
            return Some(Self::constant(Rational::zero()));
        }
        let mut coeffs = BTreeMap::new();
        for (name, c) in &self.coeffs {
            let nc = c.checked_mul(factor)?;
            if !nc.is_zero() {
                coeffs.insert(name.clone(), nc);
            }
        }
        Some(Self {
            coeffs,
            k: self.k.checked_mul(factor)?,
        })
    }

    fn eval(&self, assign: &BTreeMap<String, Rational>) -> Option<Rational> {
        let mut acc = self.k;
        for (name, c) in &self.coeffs {
            let v = assign.get(name)?;
            acc = acc.checked_add(&c.checked_mul(v)?)?;
        }
        Some(acc)
    }

    fn substitute(&self, var: &str, replacement: &LinExpr) -> Option<Self> {
        let Some(c) = self.coeffs.get(var).copied() else {
            return Some(self.clone());
        };
        let mut base = self.clone();
        base.coeffs.remove(var);
        let scaled = replacement.scale(&c)?;
        base.add(&scaled)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum CKind {
    Lt,
    Le,
    Eq,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Constraint {
    expr: LinExpr,
    kind: CKind,
}

enum LinearResult {
    Sat(Model),
    Unsat,
    Unknown(String),
}

fn is_all_int(expr: &LinExpr, sorts: &BTreeMap<String, Sort>) -> bool {
    !expr.coeffs.is_empty()
        && expr
            .coeffs
            .keys()
            .all(|v| sorts.get(v).unwrap_or(&Sort::Int).is_int_like())
}

/// Endurecimiento entero exacto usando `gcd` (sólido para QF-LIA).
fn tighten_constraint(
    c: Constraint,
    sorts: &BTreeMap<String, Sort>,
) -> Result<Option<Constraint>, String> {
    if c.expr.coeffs.is_empty() {
        let ok = match c.kind {
            CKind::Eq => c.expr.k.is_zero(),
            CKind::Le => !c.expr.k.is_positive(),
            CKind::Lt => c.expr.k.is_negative(),
        };
        return Ok(if ok {
            None
        } else {
            return Err("unsat".to_string());
        });
    }

    if !is_all_int(&c.expr, sorts) {
        return Ok(Some(c));
    }

    let mut denom_lcm: u128 = c.expr.k.den().unsigned_abs();
    for coeff in c.expr.coeffs.values() {
        let Some(next) = lcm_u128(denom_lcm, coeff.den().unsigned_abs()) else {
            return Ok(Some(c));
        };
        denom_lcm = next;
    }
    let Ok(scale_i128) = i128::try_from(denom_lcm) else {
        return Ok(Some(c));
    };
    let scale = Rational::from_int(scale_i128);
    let Some(mut scaled) = c.expr.scale(&scale) else {
        return Ok(Some(c));
    };

    let mut kind = c.kind;
    if matches!(kind, CKind::Lt) {
        let Some(k1) = scaled.k.checked_add(&Rational::one()) else {
            return Ok(Some(c));
        };
        scaled.k = k1;
        kind = CKind::Le;
    }

    let mut g: u128 = 0;
    for coeff in scaled.coeffs.values() {
        g = gcd_u128(g, coeff.num().unsigned_abs());
    }
    if g > 1 {
        let Ok(g_i128) = i128::try_from(g) else {
            return Ok(Some(Constraint { expr: scaled, kind }));
        };
        let inv_g = Rational::new(1, g_i128).unwrap();
        let Some(divided) = scaled.scale(&inv_g) else {
            return Ok(Some(Constraint { expr: scaled, kind }));
        };
        match kind {
            CKind::Eq => {
                if !divided.k.is_integer() {
                    return Err("unsat".to_string());
                }
                scaled = divided;
            }
            CKind::Le => {
                let Some(k_ceil) = divided.k.ceil() else {
                    return Ok(Some(Constraint { expr: scaled, kind }));
                };
                scaled = divided;
                scaled.k = Rational::from_int(k_ceil);
            }
            CKind::Lt => unreachable!(),
        }
    }

    Ok(Some(Constraint { expr: scaled, kind }))
}

struct ElimBound {
    strict: bool,
    expr: LinExpr,
}

struct ElimRecord {
    var: String,
    lowers: Vec<ElimBound>,
    uppers: Vec<ElimBound>,
}

fn solve_linear_system(
    mut constraints: Vec<Constraint>,
    sorts: &BTreeMap<String, Sort>,
) -> LinearResult {
    let mut tightened = Vec::new();
    for c in constraints.drain(..) {
        match tighten_constraint(c, sorts) {
            Ok(Some(tc)) => tightened.push(tc),
            Ok(None) => {}
            Err(_) => return LinearResult::Unsat,
        }
    }
    constraints = tightened;

    let mut elim_eqs: Vec<(String, LinExpr)> = Vec::new();
    let mut inequalities: Vec<Constraint> = Vec::new();
    let mut pending = constraints;

    while let Some(c) = pending.pop() {
        if !matches!(c.kind, CKind::Eq) {
            inequalities.push(c);
            continue;
        }
        if c.expr.coeffs.is_empty() {
            if c.expr.k.is_zero() {
                continue;
            }
            return LinearResult::Unsat;
        }

        let pivot = choose_eq_pivot(&c.expr, sorts);
        let Some(var) = pivot else {
            let Some(neg) = c.expr.neg() else {
                return LinearResult::Unknown("Desbordamiento al dividir igualdad".to_string());
            };
            inequalities.push(Constraint {
                expr: c.expr,
                kind: CKind::Le,
            });
            inequalities.push(Constraint {
                expr: neg,
                kind: CKind::Le,
            });
            continue;
        };

        let coeff = c.expr.coeffs[&var];
        let Some(inv_neg) = Rational::new(-1, 1).and_then(|m1| m1.checked_div(&coeff)) else {
            return LinearResult::Unknown("Desbordamiento al despejar igualdad".to_string());
        };
        let mut rhs = c.expr.clone();
        rhs.coeffs.remove(&var);
        let Some(replacement) = rhs.scale(&inv_neg) else {
            return LinearResult::Unknown("Desbordamiento al escalar igualdad".to_string());
        };

        elim_eqs.push((var.clone(), replacement.clone()));

        let mut next_pending = Vec::with_capacity(pending.len());
        for p in pending {
            let Some(sub) = p.expr.substitute(&var, &replacement) else {
                return LinearResult::Unknown("Desbordamiento al sustituir igualdad".to_string());
            };
            match tighten_constraint(
                Constraint {
                    expr: sub,
                    kind: p.kind,
                },
                sorts,
            ) {
                Ok(Some(tc)) => next_pending.push(tc),
                Ok(None) => {}
                Err(_) => return LinearResult::Unsat,
            }
        }
        pending = next_pending;

        let mut next_ineqs = Vec::with_capacity(inequalities.len());
        for iq in inequalities {
            let Some(sub) = iq.expr.substitute(&var, &replacement) else {
                return LinearResult::Unknown(
                    "Desbordamiento al sustituir desigualdad".to_string(),
                );
            };
            match tighten_constraint(
                Constraint {
                    expr: sub,
                    kind: iq.kind,
                },
                sorts,
            ) {
                Ok(Some(tc)) => next_ineqs.push(tc),
                Ok(None) => {}
                Err(_) => return LinearResult::Unsat,
            }
        }
        inequalities = next_ineqs;
    }

    let mut vars_set = BTreeSet::new();
    for c in &inequalities {
        for v in c.expr.coeffs.keys() {
            vars_set.insert(v.clone());
        }
    }
    let vars_order: Vec<String> = vars_set.into_iter().collect();
    let mut records: Vec<ElimRecord> = Vec::with_capacity(vars_order.len());
    let mut current = dedup_constraints(inequalities);

    for var in &vars_order {
        let mut lowers = Vec::new();
        let mut uppers = Vec::new();
        let mut rest = Vec::new();

        for c in current {
            let Some(&coeff) = c.expr.coeffs.get(var) else {
                rest.push(c);
                continue;
            };
            let strict = matches!(c.kind, CKind::Lt);
            let mut without = c.expr.clone();
            without.coeffs.remove(var);
            let Some(inv_neg) = Rational::new(-1, 1).and_then(|m1| m1.checked_div(&coeff)) else {
                return LinearResult::Unknown("Desbordamiento en Fourier-Motzkin".to_string());
            };
            let Some(bound) = without.scale(&inv_neg) else {
                return LinearResult::Unknown("Desbordamiento en cota Fourier-Motzkin".to_string());
            };

            if coeff.is_positive() {
                uppers.push(ElimBound {
                    strict,
                    expr: bound,
                });
            } else {
                lowers.push(ElimBound {
                    strict,
                    expr: bound,
                });
            }
        }

        let mut generated = rest;
        for lo in &lowers {
            for hi in &uppers {
                let Some(diff) = lo.expr.sub(&hi.expr) else {
                    return LinearResult::Unknown("Desbordamiento combinando cotas".to_string());
                };
                let kind = if lo.strict || hi.strict {
                    CKind::Lt
                } else {
                    CKind::Le
                };
                match tighten_constraint(Constraint { expr: diff, kind }, sorts) {
                    Ok(Some(tc)) => generated.push(tc),
                    Ok(None) => {}
                    Err(_) => return LinearResult::Unsat,
                }
                if generated.len() > MAX_FM_CONSTRAINTS {
                    return LinearResult::Unknown(
                        "Límite de restricciones Fourier-Motzkin excedido".to_string(),
                    );
                }
            }
        }

        records.push(ElimRecord {
            var: var.clone(),
            lowers,
            uppers,
        });
        current = dedup_constraints(generated);
    }

    let mut assign: BTreeMap<String, Rational> = BTreeMap::new();
    for rec in records.iter().rev() {
        let is_int = sorts.get(&rec.var).unwrap_or(&Sort::Int).is_int_like();
        let mut lo: Option<(Rational, bool)> = None;
        let mut hi: Option<(Rational, bool)> = None;

        for b in &rec.lowers {
            let Some(val) = b.expr.eval(&assign) else {
                return LinearResult::Unknown("Desbordamiento evaluando cota inferior".to_string());
            };
            lo = Some(match lo {
                None => (val, b.strict),
                Some((cur, cur_s)) => match val.cmp_checked(&cur) {
                    Some(Ordering::Greater) => (val, b.strict),
                    Some(Ordering::Equal) => (cur, cur_s || b.strict),
                    Some(Ordering::Less) => (cur, cur_s),
                    None => return LinearResult::Unknown("Overflow comparando cotas".to_string()),
                },
            });
        }
        for b in &rec.uppers {
            let Some(val) = b.expr.eval(&assign) else {
                return LinearResult::Unknown("Desbordamiento evaluando cota superior".to_string());
            };
            hi = Some(match hi {
                None => (val, b.strict),
                Some((cur, cur_s)) => match val.cmp_checked(&cur) {
                    Some(Ordering::Less) => (val, b.strict),
                    Some(Ordering::Equal) => (cur, cur_s || b.strict),
                    Some(Ordering::Greater) => (cur, cur_s),
                    None => return LinearResult::Unknown("Overflow comparando cotas".to_string()),
                },
            });
        }

        let Some(chosen) = pick_value(lo, hi, is_int) else {
            return LinearResult::Unknown(
                "No se encontró testigo entero en el intervalo factible".to_string(),
            );
        };
        assign.insert(rec.var.clone(), chosen);
    }

    for (var, expr) in elim_eqs.iter().rev() {
        let Some(val) = expr.eval(&assign) else {
            return LinearResult::Unknown("Desbordamiento evaluando igualdad".to_string());
        };
        let is_int = sorts.get(var).unwrap_or(&Sort::Int).is_int_like();
        if is_int && !val.is_integer() {
            return LinearResult::Unknown(
                "La solución racional asigna un valor no entero a una variable Int".to_string(),
            );
        }
        assign.insert(var.clone(), val);
    }

    let mut model = Model::new();
    for (var, val) in assign {
        let sort = sorts.get(&var).unwrap_or(&Sort::Int);
        if sort.is_int_like() {
            if !val.is_integer() {
                return LinearResult::Unknown(
                    "Valor no entero asignado a variable Int".to_string(),
                );
            }
            model.insert(var, Value::Int(val.num()));
        } else {
            model.insert(var, Value::Real(val));
        }
    }
    LinearResult::Sat(model)
}

fn choose_eq_pivot(expr: &LinExpr, sorts: &BTreeMap<String, Sort>) -> Option<String> {
    for name in expr.coeffs.keys() {
        if matches!(sorts.get(name), Some(Sort::Real)) {
            return Some(name.clone());
        }
    }
    if is_all_int(expr, sorts) {
        for (name, c) in &expr.coeffs {
            if c.is_integer() && c.num().unsigned_abs() == 1 {
                return Some(name.clone());
            }
        }
    }
    None
}

fn dedup_constraints(items: Vec<Constraint>) -> Vec<Constraint> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for c in items {
        let key = format!("{:?}", c);
        if seen.insert(key) {
            out.push(c);
        }
    }
    out
}

fn satisfies_bounds(
    v: &Rational,
    lo: Option<(Rational, bool)>,
    hi: Option<(Rational, bool)>,
) -> bool {
    if let Some((l, strict)) = lo {
        match v.cmp_checked(&l) {
            Some(Ordering::Greater) => {}
            Some(Ordering::Equal) if !strict => {}
            _ => return false,
        }
    }
    if let Some((u, strict)) = hi {
        match v.cmp_checked(&u) {
            Some(Ordering::Less) => {}
            Some(Ordering::Equal) if !strict => {}
            _ => return false,
        }
    }
    true
}

fn lower_int_bound(lo: Option<(Rational, bool)>) -> Option<Option<i128>> {
    match lo {
        None => Some(None),
        Some((l, true)) => Some(Some(l.floor()?.checked_add(1)?)),
        Some((l, false)) => Some(Some(l.ceil()?)),
    }
}

fn upper_int_bound(hi: Option<(Rational, bool)>) -> Option<Option<i128>> {
    match hi {
        None => Some(None),
        Some((u, true)) => Some(Some(u.ceil()?.checked_sub(1)?)),
        Some((u, false)) => Some(Some(u.floor()?)),
    }
}

fn pick_value(
    lo: Option<(Rational, bool)>,
    hi: Option<(Rational, bool)>,
    is_int: bool,
) -> Option<Rational> {
    let zero = Rational::zero();
    if satisfies_bounds(&zero, lo, hi) {
        return Some(zero);
    }

    if is_int {
        let min_int = lower_int_bound(lo)?;
        let max_int = upper_int_bound(hi)?;

        let chosen = match (min_int, max_int) {
            (Some(a), Some(b)) if a > b => return None,
            (Some(a), Some(b)) => {
                if a <= 0 && b >= 0 {
                    0
                } else if a > 0 {
                    a
                } else {
                    b
                }
            }
            (Some(a), None) => a.max(0),
            (None, Some(b)) => b.min(0),
            (None, None) => 0,
        };
        return Some(Rational::from_int(chosen));
    }

    let min_int = lower_int_bound(lo)?;
    let max_int = upper_int_bound(hi)?;

    let mut int_candidates = Vec::new();
    if let Some(a) = min_int {
        int_candidates.push(Rational::from_int(a));
    }
    if let Some(b) = max_int {
        int_candidates.push(Rational::from_int(b));
    }
    int_candidates.sort_by_key(|r| r.num().unsigned_abs());
    for cand in int_candidates {
        if satisfies_bounds(&cand, lo, hi) {
            return Some(cand);
        }
    }

    match (lo, hi) {
        (Some((l, _)), Some((u, _))) => {
            let mid = l.checked_add(&u)?.checked_div(&Rational::from_int(2))?;
            satisfies_bounds(&mid, lo, hi).then_some(mid)
        }
        (Some((l, _)), None) => l.checked_add(&Rational::one()),
        (None, Some((u, _))) => u.checked_sub(&Rational::one()),
        (None, None) => Some(zero),
    }
}
