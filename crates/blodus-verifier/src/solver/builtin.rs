//! Solver SMT exacto integrado en Rust puro para QF-LIA / QF-LRA + booleanos.
//!
//! **Regla de solidez:**
//! - Solo devuelve `Unsat` cuando la relajación lineal/racional (con endurecimiento entero
//!   sólido por `gcd`) es demostrablemente infactible.
//! - Solo devuelve `Sat(model)` tras validar el modelo sobre la fórmula **original** con
//!   `Term::eval`.
//! - Cualquier no linealidad, desbordamiento de `i128` o límite excedido devuelve `Unknown`.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use crate::rational::{gcd_u128, lcm_u128, Rational};
use crate::solver::{SatResult, SmtBackend, SmtQuery};
use crate::term::{ArithOp, CmpOp, Model, Sort, Term, Value};

const MAX_DNF_LEAVES: usize = 4096;
const MAX_FM_CONSTRAINTS: usize = 5000;

/// Solver exacto integrado (sin binarios externos ni C++).
#[derive(Clone, Copy, Debug, Default)]
pub struct BuiltinSolver;

impl SmtBackend for BuiltinSolver {
    fn name(&self) -> &'static str {
        "builtin-fm-exact"
    }

    fn check(&self, query: &SmtQuery) -> SatResult {
        let mut solver = SearchCtx {
            original: &query.formula,
            orig_sorts: &query.sorts,
            ext_sorts: query.sorts.clone(),
            nl_map: BTreeMap::new(),
            leaves_visited: 0,
            saw_unknown: None,
        };

        let preprocessed = preprocess(query.formula.clone(), &query.sorts);
        let nnf = to_nnf(preprocessed, false);
        let mut branch = Branch::default();

        if let Some(model) = solver.search(vec![nnf], &mut branch) {
            return SatResult::Sat(model);
        }
        if let Some(reason) = solver.saw_unknown {
            SatResult::Unknown(reason)
        } else {
            SatResult::Unsat
        }
    }
}

struct SearchCtx<'a> {
    original: &'a Term,
    orig_sorts: &'a BTreeMap<String, Sort>,
    ext_sorts: BTreeMap<String, Sort>,
    nl_map: BTreeMap<String, String>,
    leaves_visited: usize,
    saw_unknown: Option<String>,
}

#[derive(Clone, Default)]
struct Branch {
    bools: BTreeMap<String, bool>,
    arith: Vec<(CmpOp, Term, Term)>,
}

impl<'a> SearchCtx<'a> {
    fn search(&mut self, mut todo: Vec<Term>, branch: &mut Branch) -> Option<Model> {
        while let Some(term) = todo.pop() {
            match term {
                Term::Bool(true) => continue,
                Term::Bool(false) => return None,
                Term::And(items) => {
                    for item in items.into_iter().rev() {
                        todo.push(item);
                    }
                }
                Term::Or(items) => {
                    for item in items {
                        let mut next_branch = branch.clone();
                        let mut next_todo = todo.clone();
                        next_todo.push(item);
                        if let Some(model) = self.search(next_todo, &mut next_branch) {
                            return Some(model);
                        }
                    }
                    return None;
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
                    if matches!(op, CmpOp::Ne) {
                        let mut b1 = branch.clone();
                        let mut t1 = todo.clone();
                        t1.push(Term::Cmp(CmpOp::Lt, left.clone(), right.clone()));
                        if let Some(m) = self.search(t1, &mut b1) {
                            return Some(m);
                        }
                        let mut b2 = branch.clone();
                        let mut t2 = todo.clone();
                        t2.push(Term::Cmp(CmpOp::Gt, left, right));
                        return self.search(t2, &mut b2);
                    }
                    branch.arith.push((op, *left, *right));
                }
                other => {
                    self.saw_unknown.get_or_insert_with(|| {
                        format!("Construcción no soportada en DNF: {other:?}")
                    });
                    return None;
                }
            }
        }

        self.leaves_visited += 1;
        if self.leaves_visited > MAX_DNF_LEAVES {
            self.saw_unknown
                .get_or_insert_with(|| "Límite de casos DNF excedido".to_string());
            return None;
        }

        match self.solve_leaf(branch) {
            SatResult::Sat(model) => Some(model),
            SatResult::Unsat => None,
            SatResult::Unknown(reason) => {
                self.saw_unknown.get_or_insert(reason);
                None
            }
        }
    }

    fn solve_leaf(&mut self, branch: &Branch) -> SatResult {
        let mut constraints = Vec::new();
        for (op, left, right) in &branch.arith {
            let Some(l_expr) = self.linearize(left) else {
                return SatResult::Unknown("Desbordamiento al linealizar término".to_string());
            };
            let Some(r_expr) = self.linearize(right) else {
                return SatResult::Unknown("Desbordamiento al linealizar término".to_string());
            };
            let Some(diff) = l_expr.sub(&r_expr) else {
                return SatResult::Unknown("Desbordamiento en resta lineal".to_string());
            };

            let (kind, expr) = match op {
                CmpOp::Eq => (CKind::Eq, diff),
                CmpOp::Lt => (CKind::Lt, diff),
                CmpOp::Le => (CKind::Le, diff),
                CmpOp::Gt => {
                    let Some(neg) = diff.neg() else {
                        return SatResult::Unknown("Desbordamiento al negar expresión".to_string());
                    };
                    (CKind::Lt, neg)
                }
                CmpOp::Ge => {
                    let Some(neg) = diff.neg() else {
                        return SatResult::Unknown("Desbordamiento al negar expresión".to_string());
                    };
                    (CKind::Le, neg)
                }
                CmpOp::Ne => return SatResult::Unknown("Desigualdad != inesperada".to_string()),
            };

            constraints.push(Constraint { expr, kind });
        }

        let Some(mut model) = (match solve_linear_system(constraints, &self.ext_sorts) {
            LinearResult::Sat(m) => Some(m),
            LinearResult::Unsat => return SatResult::Unsat,
            LinearResult::Unknown(r) => return SatResult::Unknown(r),
        }) else {
            return SatResult::Unsat;
        };

        // Completar variables booleanas asignadas en la rama.
        for (name, &val) in &branch.bools {
            model.insert(name.clone(), Value::Bool(val));
        }

        // Completar variables libres originales ausentes con 0 / false.
        let mut all_vars = self.original.free_vars();
        for name in self.orig_sorts.keys() {
            if !name.contains('#') {
                all_vars.insert(name.clone());
            }
        }
        for name in all_vars {
            if let std::collections::btree_map::Entry::Vacant(e) = model.entry(name) {
                let sort = self.orig_sorts.get(e.key()).unwrap_or(&Sort::Int);
                let default = match sort {
                    Sort::Bool => Value::Bool(false),
                    Sort::Real => Value::Real(Rational::zero()),
                    Sort::Int | Sort::Enum(_) => Value::Int(0),
                };
                e.insert(default);
            }
        }

        // Validar SIEMPRE sobre la fórmula original exacta.
        match self.original.eval(&model) {
            Some(Value::Bool(true)) => {
                // Ocultar variables auxiliares de linealización `nl#...`.
                let cleaned: Model = model
                    .into_iter()
                    .filter(|(k, _)| !k.starts_with("nl#"))
                    .collect();
                SatResult::Sat(cleaned)
            }
            _ => SatResult::Unknown(
                "Modelo espurio o aritmética no lineal (se requiere Z3 para demostrarlo)"
                    .to_string(),
            ),
        }
    }

    fn linearize(&mut self, term: &Term) -> Option<LinExpr> {
        match term {
            Term::Int(v) => Some(LinExpr::constant(Rational::from_int(*v))),
            Term::Real(r) => Some(LinExpr::constant(*r)),
            Term::Var(name) => Some(LinExpr::var(name.clone(), Rational::one())),
            Term::Neg(inner) => self.linearize(inner)?.neg(),
            Term::Arith(ArithOp::Add, a, b) => {
                let la = self.linearize(a)?;
                let lb = self.linearize(b)?;
                la.add(&lb)
            }
            Term::Arith(ArithOp::Sub, a, b) => {
                let la = self.linearize(a)?;
                let lb = self.linearize(b)?;
                la.sub(&lb)
            }
            Term::Arith(ArithOp::Mul, a, b) => {
                let la = self.linearize(a)?;
                let lb = self.linearize(b)?;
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
                    let la = self.linearize(a)?;
                    let lb = self.linearize(b)?;
                    if let Some(c) = lb.as_constant() {
                        if !c.is_zero() {
                            let inv = Rational::one().checked_div(&c)?;
                            return la.scale(&inv);
                        }
                    }
                }
                Some(self.abstract_nonlinear(term))
            }
            Term::Arith(ArithOp::Mod, _, _) => Some(self.abstract_nonlinear(term)),
            _ => Some(self.abstract_nonlinear(term)),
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

// -----------------------------------------------------------------------------
// Preprocesamiento: Implies, lifting de Ite, Eq/Ne booleano y NNF
// -----------------------------------------------------------------------------

fn preprocess(term: Term, sorts: &BTreeMap<String, Sort>) -> Term {
    match term {
        Term::Implies(a, b) => {
            let pa = preprocess(*a, sorts);
            let pb = preprocess(*b, sorts);
            Term::Or(vec![Term::Not(Box::new(pa)), pb])
        }
        Term::Not(inner) => Term::Not(Box::new(preprocess(*inner, sorts))),
        Term::And(items) => Term::And(items.into_iter().map(|t| preprocess(t, sorts)).collect()),
        Term::Or(items) => Term::Or(items.into_iter().map(|t| preprocess(t, sorts)).collect()),
        Term::Cmp(op, a, b) => {
            let sa = a.infer_sort(sorts);
            let sb = b.infer_sort(sorts);
            if matches!(sa, Sort::Bool) || matches!(sb, Sort::Bool) {
                let pa = preprocess(*a, sorts);
                let pb = preprocess(*b, sorts);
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
            if let Some((cond, t_br, e_br)) = lift_first_ite(&a, &b, op) {
                let pc = preprocess(cond, sorts);
                let pt = preprocess(t_br, sorts);
                let pe = preprocess(e_br, sorts);
                Term::Or(vec![
                    Term::And(vec![pc.clone(), pt]),
                    Term::And(vec![Term::Not(Box::new(pc)), pe]),
                ])
            } else {
                Term::Cmp(op, a, b)
            }
        }
        Term::Ite(c, t, e) => {
            let pc = preprocess(*c, sorts);
            let pt = preprocess(*t, sorts);
            let pe = preprocess(*e, sorts);
            Term::Or(vec![
                Term::And(vec![pc.clone(), pt]),
                Term::And(vec![Term::Not(Box::new(pc)), pe]),
            ])
        }
        other => other,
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

    // Escalar todos los coeficientes y k para que sean enteros.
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
        // Sobre enteros: a + k < 0  <=>  a + k <= -1  <=>  a + (k + 1) <= 0.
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
    // Paso 1: endurecimiento entero inicial y filtro de constantes.
    let mut tightened = Vec::new();
    for c in constraints.drain(..) {
        match tighten_constraint(c, sorts) {
            Ok(Some(tc)) => tightened.push(tc),
            Ok(None) => {}
            Err(_) => return LinearResult::Unsat,
        }
    }
    constraints = tightened;

    // Paso 2: eliminación de igualdades por sustitución (prefiriendo pivote Real o entero ±1).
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
            // No es seguro sustituir sin introducir fracciones en enteros: dividir en <= y >=.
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

    // Paso 3: Fourier–Motzkin sobre las desigualdades restantes en orden determinista.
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
                // coeff * var + without <= 0  =>  var <= -without / coeff
                uppers.push(ElimBound {
                    strict,
                    expr: bound,
                });
            } else {
                // coeff * var + without <= 0  =>  var >= -without / coeff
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

    // Paso 4: retrosustitución eligiendo el valor más cercano a 0.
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

    // Paso 5: reconstruir variables eliminadas por igualdad.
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
    // Preferir variable Real.
    for name in expr.coeffs.keys() {
        if matches!(sorts.get(name), Some(Sort::Real)) {
            return Some(name.clone());
        }
    }
    // Variable Int solo con coeficiente ±1 si todas las variables de la igualdad son Int.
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

    // Variable Real: intentar entero más cercano a 0; si no cabe, usar punto medio o desplazamiento.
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
