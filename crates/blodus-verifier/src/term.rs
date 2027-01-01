//! Representación intermedia lógica (`Term`), evaluación exacta y emisión SMT-LIB2.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

pub use blodus_ast::QuantifierKind;

use crate::rational::Rational;

/// Tipos lógicos de primer orden enviados al solver SMT.
///
/// `Enum(name)` se codifica como `Int` en el solver y se decodifica al nombre de variante
/// al construir contraejemplos.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Sort {
    Int,
    Real,
    Bool,
    Enum(String),
    Array(Box<Sort>),
}

impl Sort {
    pub fn is_int_like(&self) -> bool {
        matches!(self, Self::Int | Self::Enum(_))
    }

    pub fn is_numeric(&self) -> bool {
        matches!(self, Self::Int | Self::Real | Self::Enum(_))
    }

    pub fn to_smtlib(&self) -> String {
        match self {
            Self::Int | Self::Enum(_) => "Int".to_string(),
            Self::Real => "Real".to_string(),
            Self::Bool => "Bool".to_string(),
            Self::Array(elem) => format!("(Array Int {})", elem.to_smtlib()),
        }
    }
}

/// Operadores de comparación lógica.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl CmpOp {
    pub fn negate(self) -> Self {
        match self {
            Self::Eq => Self::Ne,
            Self::Ne => Self::Eq,
            Self::Lt => Self::Ge,
            Self::Le => Self::Gt,
            Self::Gt => Self::Le,
            Self::Ge => Self::Lt,
        }
    }
}

/// Operadores aritméticos.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ArithOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
}

/// Término lógico usado en cálculo WP y obligaciones SMT.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    Int(i128),
    Real(Rational),
    Bool(bool),
    Var(String),
    Not(Box<Term>),
    And(Vec<Term>),
    Or(Vec<Term>),
    Implies(Box<Term>, Box<Term>),
    Ite(Box<Term>, Box<Term>, Box<Term>),
    Cmp(CmpOp, Box<Term>, Box<Term>),
    Arith(ArithOp, Box<Term>, Box<Term>),
    Neg(Box<Term>),
    Select(Box<Term>, Box<Term>),
    Store(Box<Term>, Box<Term>, Box<Term>),
    ArrayLen(Box<Term>),
    Quantifier {
        kind: QuantifierKind,
        var: String,
        start: Box<Term>,
        end: Box<Term>,
        body: Box<Term>,
    },
}

impl std::ops::Not for Term {
    type Output = Term;

    fn not(self) -> Term {
        match self {
            Term::Bool(b) => Term::Bool(!b),
            Term::Not(x) => *x,
            other => Term::Not(Box::new(other)),
        }
    }
}

impl Term {
    pub fn and(a: Term, b: Term) -> Term {
        match (a, b) {
            (Term::Bool(false), _) | (_, Term::Bool(false)) => Term::Bool(false),
            (Term::Bool(true), other) | (other, Term::Bool(true)) => other,
            (left, right) => {
                let mut items = Vec::new();
                push_and(&mut items, left);
                push_and(&mut items, right);
                if items.is_empty() {
                    Term::Bool(true)
                } else if items.len() == 1 {
                    items.pop().unwrap()
                } else {
                    Term::And(items)
                }
            }
        }
    }

    pub fn and_all(terms: impl IntoIterator<Item = Term>) -> Term {
        let mut acc = Term::Bool(true);
        for t in terms {
            acc = Term::and(acc, t);
            if matches!(acc, Term::Bool(false)) {
                return Term::Bool(false);
            }
        }
        acc
    }

    pub fn or(a: Term, b: Term) -> Term {
        match (a, b) {
            (Term::Bool(true), _) | (_, Term::Bool(true)) => Term::Bool(true),
            (Term::Bool(false), other) | (other, Term::Bool(false)) => other,
            (left, right) => {
                let mut items = Vec::new();
                push_or(&mut items, left);
                push_or(&mut items, right);
                if items.is_empty() {
                    Term::Bool(false)
                } else if items.len() == 1 {
                    items.pop().unwrap()
                } else {
                    Term::Or(items)
                }
            }
        }
    }

    pub fn or_all(terms: impl IntoIterator<Item = Term>) -> Term {
        let mut acc = Term::Bool(false);
        for t in terms {
            acc = Term::or(acc, t);
            if matches!(acc, Term::Bool(true)) {
                return Term::Bool(true);
            }
        }
        acc
    }

    pub fn implies(a: Term, b: Term) -> Term {
        match (a, b) {
            (Term::Bool(false), _) | (_, Term::Bool(true)) => Term::Bool(true),
            (Term::Bool(true), other) => other,
            (other, Term::Bool(false)) => !other,
            (left, right) => Term::Implies(Box::new(left), Box::new(right)),
        }
    }

    pub fn eq(a: Term, b: Term) -> Term {
        Term::Cmp(CmpOp::Eq, Box::new(a), Box::new(b))
    }

    pub fn cmp(op: CmpOp, a: Term, b: Term) -> Term {
        Term::Cmp(op, Box::new(a), Box::new(b))
    }

    pub fn arith(op: ArithOp, a: Term, b: Term) -> Term {
        Term::Arith(op, Box::new(a), Box::new(b))
    }

    /// Sustitución simultánea en un solo recorrido para evitar captura/colisión entre variables.
    pub fn substitute_many(&self, map: &BTreeMap<String, Term>) -> Term {
        if map.is_empty() {
            return self.clone();
        }
        match self {
            Term::Var(name) => map.get(name).cloned().unwrap_or_else(|| self.clone()),
            Term::Int(_) | Term::Real(_) | Term::Bool(_) => self.clone(),
            Term::Not(inner) => !inner.substitute_many(map),
            Term::And(items) => Term::and_all(items.iter().map(|t| t.substitute_many(map))),
            Term::Or(items) => Term::or_all(items.iter().map(|t| t.substitute_many(map))),
            Term::Implies(a, b) => Term::implies(a.substitute_many(map), b.substitute_many(map)),
            Term::Ite(c, t, e) => Term::Ite(
                Box::new(c.substitute_many(map)),
                Box::new(t.substitute_many(map)),
                Box::new(e.substitute_many(map)),
            ),
            Term::Cmp(op, a, b) => Term::Cmp(
                *op,
                Box::new(a.substitute_many(map)),
                Box::new(b.substitute_many(map)),
            ),
            Term::Arith(op, a, b) => Term::Arith(
                *op,
                Box::new(a.substitute_many(map)),
                Box::new(b.substitute_many(map)),
            ),
            Term::Neg(inner) => Term::Neg(Box::new(inner.substitute_many(map))),
            Term::Select(arr, idx) => Term::Select(
                Box::new(arr.substitute_many(map)),
                Box::new(idx.substitute_many(map)),
            ),
            Term::Store(arr, idx, val) => Term::Store(
                Box::new(arr.substitute_many(map)),
                Box::new(idx.substitute_many(map)),
                Box::new(val.substitute_many(map)),
            ),
            Term::ArrayLen(arr) => Term::ArrayLen(Box::new(arr.substitute_many(map))),
            Term::Quantifier {
                kind,
                var,
                start,
                end,
                body,
            } => {
                let new_start = start.substitute_many(map);
                let new_end = end.substitute_many(map);
                let mut inner_map = map.clone();
                inner_map.remove(var);
                if inner_map.is_empty() {
                    return Term::Quantifier {
                        kind: *kind,
                        var: var.clone(),
                        start: Box::new(new_start),
                        end: Box::new(new_end),
                        body: body.clone(),
                    };
                }
                let body_free = body.free_vars();
                let mut repl_free = BTreeSet::new();
                for (k, v) in &inner_map {
                    if body_free.contains(k) {
                        v.collect_vars(&mut repl_free);
                    }
                }
                let (bound_var, final_body) = if repl_free.contains(var) {
                    let mut idx = 0usize;
                    let mut candidate = format!("{var}#a#{idx}");
                    while body_free.contains(&candidate)
                        || repl_free.contains(&candidate)
                        || inner_map.contains_key(&candidate)
                    {
                        idx += 1;
                        candidate = format!("{var}#a#{idx}");
                    }
                    let renamed = body.substitute(var, &Term::Var(candidate.clone()));
                    (candidate, renamed.substitute_many(&inner_map))
                } else {
                    (var.clone(), body.substitute_many(&inner_map))
                };
                Term::Quantifier {
                    kind: *kind,
                    var: bound_var,
                    start: Box::new(new_start),
                    end: Box::new(new_end),
                    body: Box::new(final_body),
                }
            }
        }
    }

    /// Sustituye todas las ocurrencias de `name` por `replacement`.
    pub fn substitute(&self, name: &str, replacement: &Term) -> Term {
        let mut map = BTreeMap::new();
        map.insert(name.to_string(), replacement.clone());
        self.substitute_many(&map)
    }

    /// Recolecta el conjunto ordenado de variables libres del término.
    pub fn free_vars(&self) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        self.collect_vars(&mut out);
        out
    }

    fn collect_vars(&self, out: &mut BTreeSet<String>) {
        match self {
            Term::Var(name) => {
                out.insert(name.clone());
            }
            Term::Int(_) | Term::Real(_) | Term::Bool(_) => {}
            Term::Not(t) | Term::Neg(t) | Term::ArrayLen(t) => t.collect_vars(out),
            Term::And(items) | Term::Or(items) => {
                for item in items {
                    item.collect_vars(out);
                }
            }
            Term::Implies(a, b)
            | Term::Cmp(_, a, b)
            | Term::Arith(_, a, b)
            | Term::Select(a, b) => {
                a.collect_vars(out);
                b.collect_vars(out);
            }
            Term::Ite(c, t, e) | Term::Store(c, t, e) => {
                c.collect_vars(out);
                t.collect_vars(out);
                e.collect_vars(out);
            }
            Term::Quantifier {
                var,
                start,
                end,
                body,
                ..
            } => {
                start.collect_vars(out);
                end.collect_vars(out);
                let mut body_vars = BTreeSet::new();
                body.collect_vars(&mut body_vars);
                body_vars.remove(var);
                out.extend(body_vars);
            }
        }
    }

    /// Infiere el `Sort` del término usando la tabla de sorts de variables.
    pub fn infer_sort(&self, sorts: &BTreeMap<String, Sort>) -> Sort {
        match self {
            Term::Int(_) | Term::ArrayLen(_) => Sort::Int,
            Term::Real(_) => Sort::Real,
            Term::Bool(_)
            | Term::Not(_)
            | Term::And(_)
            | Term::Or(_)
            | Term::Implies(_, _)
            | Term::Cmp(_, _, _)
            | Term::Quantifier { .. } => Sort::Bool,
            Term::Var(name) => sorts.get(name).cloned().unwrap_or(Sort::Int),
            Term::Store(arr, _, _) => arr.infer_sort(sorts),
            Term::Select(arr, _) => match arr.infer_sort(sorts) {
                Sort::Array(elem) => *elem,
                _ => Sort::Int,
            },
            Term::Neg(inner) => {
                let s = inner.infer_sort(sorts);
                if matches!(s, Sort::Real) {
                    Sort::Real
                } else {
                    Sort::Int
                }
            }
            Term::Ite(_, t, e) => {
                let st = t.infer_sort(sorts);
                let se = e.infer_sort(sorts);
                if matches!(st, Sort::Real) || matches!(se, Sort::Real) {
                    Sort::Real
                } else {
                    st
                }
            }
            Term::Arith(_, a, b) => {
                if matches!(a.infer_sort(sorts), Sort::Real)
                    || matches!(b.infer_sort(sorts), Sort::Real)
                {
                    Sort::Real
                } else {
                    Sort::Int
                }
            }
        }
    }

    /// Evalúa el término sobre un modelo concreto usando aritmética exacta.
    ///
    /// División y módulo sobre enteros siguen truncamiento hacia cero (semántica de Rust).
    /// Devuelve `None` ante variables faltantes, división por cero o desbordamiento de `i128`.
    pub fn eval(&self, model: &Model) -> Option<Value> {
        match self {
            Term::Int(v) => Some(Value::Int(*v)),
            Term::Real(r) => Some(Value::Real(*r)),
            Term::Bool(b) => Some(Value::Bool(*b)),
            Term::Var(name) => model.get(name).copied(),
            Term::Not(inner) => match inner.eval(model)? {
                Value::Bool(b) => Some(Value::Bool(!b)),
                _ => None,
            },
            Term::And(items) => {
                let mut acc = true;
                for item in items {
                    match item.eval(model)? {
                        Value::Bool(b) => acc = acc && b,
                        _ => return None,
                    }
                }
                Some(Value::Bool(acc))
            }
            Term::Or(items) => {
                let mut acc = false;
                for item in items {
                    match item.eval(model)? {
                        Value::Bool(b) => acc = acc || b,
                        _ => return None,
                    }
                }
                Some(Value::Bool(acc))
            }
            Term::Implies(a, b) => match (a.eval(model)?, b.eval(model)?) {
                (Value::Bool(x), Value::Bool(y)) => Some(Value::Bool(!x || y)),
                _ => None,
            },
            Term::Ite(c, t, e) => match c.eval(model)? {
                Value::Bool(true) => t.eval(model),
                Value::Bool(false) => e.eval(model),
                _ => None,
            },
            Term::Neg(inner) => match inner.eval(model)? {
                Value::Int(v) => Some(Value::Int(v.checked_neg()?)),
                Value::Real(r) => Some(Value::Real(r.checked_neg()?)),
                Value::Bool(_) => None,
            },
            Term::Arith(op, a, b) => eval_arith(*op, a.eval(model)?, b.eval(model)?),
            Term::Cmp(op, a, b) => eval_cmp(*op, a.eval(model)?, b.eval(model)?),
            Term::ArrayLen(arr) => eval_array_len(arr, model),
            Term::Select(arr, idx) => {
                let Value::Int(i) = idx.eval(model)? else {
                    return None;
                };
                eval_select(arr, i, model)
            }
            Term::Store(_, _, _) => None,
            Term::Quantifier {
                kind,
                var,
                start,
                end,
                body,
            } => eval_quantifier(*kind, var, start, end, body, model),
        }
    }

    /// Serializa el término a sintaxis SMT-LIB2, citando todos los símbolos con `|...|`.
    pub fn to_smtlib(&self, sorts: &BTreeMap<String, Sort>) -> String {
        match self {
            Term::Int(v) => {
                if *v < 0 {
                    format!("(- {})", v.unsigned_abs())
                } else {
                    v.to_string()
                }
            }
            Term::Real(r) => r.to_smtlib(),
            Term::Bool(b) => if *b { "true" } else { "false" }.to_string(),
            Term::Var(name) => quote_symbol(name),
            Term::Not(inner) => format!("(not {})", inner.to_smtlib(sorts)),
            Term::And(items) => {
                if items.is_empty() {
                    "true".to_string()
                } else if items.len() == 1 {
                    items[0].to_smtlib(sorts)
                } else {
                    let parts: Vec<_> = items.iter().map(|t| t.to_smtlib(sorts)).collect();
                    format!("(and {})", parts.join(" "))
                }
            }
            Term::Or(items) => {
                if items.is_empty() {
                    "false".to_string()
                } else if items.len() == 1 {
                    items[0].to_smtlib(sorts)
                } else {
                    let parts: Vec<_> = items.iter().map(|t| t.to_smtlib(sorts)).collect();
                    format!("(or {})", parts.join(" "))
                }
            }
            Term::Implies(a, b) => format!("(=> {} {})", a.to_smtlib(sorts), b.to_smtlib(sorts)),
            Term::Ite(c, t, e) => {
                let st = t.infer_sort(sorts);
                let se = e.infer_sort(sorts);
                let promote_real = matches!(st, Sort::Real) || matches!(se, Sort::Real);
                let ts = if promote_real && st.is_int_like() {
                    format!("(to_real {})", t.to_smtlib(sorts))
                } else {
                    t.to_smtlib(sorts)
                };
                let es = if promote_real && se.is_int_like() {
                    format!("(to_real {})", e.to_smtlib(sorts))
                } else {
                    e.to_smtlib(sorts)
                };
                format!("(ite {} {} {})", c.to_smtlib(sorts), ts, es)
            }
            Term::Neg(inner) => format!("(- {})", inner.to_smtlib(sorts)),
            Term::Cmp(op, a, b) => {
                let sa = a.infer_sort(sorts);
                let sb = b.infer_sort(sorts);
                let (as_s, bs_s) = coerce_pair(a, &sa, b, &sb, sorts);
                let sym = match op {
                    CmpOp::Eq => "=",
                    CmpOp::Ne => "distinct",
                    CmpOp::Lt => "<",
                    CmpOp::Le => "<=",
                    CmpOp::Gt => ">",
                    CmpOp::Ge => ">=",
                };
                format!("({sym} {as_s} {bs_s})")
            }
            Term::Arith(op, a, b) => {
                let sa = a.infer_sort(sorts);
                let sb = b.infer_sort(sorts);
                let is_real = matches!(sa, Sort::Real) || matches!(sb, Sort::Real);
                let (as_s, bs_s) = coerce_pair(a, &sa, b, &sb, sorts);
                match (op, is_real) {
                    (ArithOp::Add, _) => format!("(+ {as_s} {bs_s})"),
                    (ArithOp::Sub, _) => format!("(- {as_s} {bs_s})"),
                    (ArithOp::Mul, _) => format!("(* {as_s} {bs_s})"),
                    (ArithOp::Div, true) => format!("(/ {as_s} {bs_s})"),
                    (ArithOp::Div, false) => trunc_div_smt(&as_s, &bs_s),
                    (ArithOp::Mod, false) => {
                        let q = trunc_div_smt(&as_s, &bs_s);
                        format!("(- {as_s} (* {bs_s} {q}))")
                    }
                    (ArithOp::Mod, true) => {
                        format!("(- {as_s} (* {bs_s} (to_int (/ {as_s} {bs_s}))))")
                    }
                }
            }
            Term::Select(arr, idx) => {
                format!("(select {} {})", arr.to_smtlib(sorts), idx.to_smtlib(sorts))
            }
            Term::Store(arr, idx, val) => {
                let val_s = match arr.infer_sort(sorts) {
                    Sort::Array(elem) if matches!(*elem, Sort::Real) => {
                        if val.infer_sort(sorts).is_int_like() {
                            format!("(to_real {})", val.to_smtlib(sorts))
                        } else {
                            val.to_smtlib(sorts)
                        }
                    }
                    _ => val.to_smtlib(sorts),
                };
                format!(
                    "(store {} {} {})",
                    arr.to_smtlib(sorts),
                    idx.to_smtlib(sorts),
                    val_s
                )
            }
            Term::ArrayLen(arr) => array_len_smtlib(arr, sorts),
            Term::Quantifier {
                kind,
                var,
                start,
                end,
                body,
            } => {
                let v_sym = quote_symbol(var);
                let s_smt = start.to_smtlib(sorts);
                let e_smt = end.to_smtlib(sorts);
                let mut inner_sorts = sorts.clone();
                inner_sorts.insert(var.clone(), Sort::Int);
                let b_smt = body.to_smtlib(&inner_sorts);
                let guard = format!("(and (<= {s_smt} {v_sym}) (< {v_sym} {e_smt}))");
                match kind {
                    QuantifierKind::ForAll => {
                        format!("(forall (({v_sym} Int)) (=> {guard} {b_smt}))")
                    }
                    QuantifierKind::Exists => {
                        format!("(exists (({v_sym} Int)) (and (<= {s_smt} {v_sym}) (< {v_sym} {e_smt}) {b_smt}))")
                    }
                }
            }
        }
    }
}

fn array_len_smtlib(arr: &Term, sorts: &BTreeMap<String, Sort>) -> String {
    match arr {
        Term::Var(name) => quote_symbol(&format!("{name}.len")),
        Term::Store(base, _, _) => array_len_smtlib(base, sorts),
        Term::Ite(c, t, e) => format!(
            "(ite {} {} {})",
            c.to_smtlib(sorts),
            array_len_smtlib(t, sorts),
            array_len_smtlib(e, sorts)
        ),
        other => format!("(|__arr_len| {})", other.to_smtlib(sorts)),
    }
}

fn eval_array_len(arr: &Term, model: &Model) -> Option<Value> {
    match arr {
        Term::Var(name) => model.get(&format!("{name}.len")).copied(),
        Term::Store(base, _, _) => eval_array_len(base, model),
        Term::Ite(c, t, e) => match c.eval(model)? {
            Value::Bool(true) => eval_array_len(t, model),
            Value::Bool(false) => eval_array_len(e, model),
            _ => None,
        },
        _ => None,
    }
}

fn eval_select(arr: &Term, idx: i128, model: &Model) -> Option<Value> {
    match arr {
        Term::Store(base, k, v) => match k.eval(model)? {
            Value::Int(ki) => {
                if ki == idx {
                    v.eval(model)
                } else {
                    eval_select(base, idx, model)
                }
            }
            _ => None,
        },
        Term::Ite(c, t, e) => match c.eval(model)? {
            Value::Bool(true) => eval_select(t, idx, model),
            Value::Bool(false) => eval_select(e, idx, model),
            _ => None,
        },
        Term::Var(name) => {
            if let Some(val) = model.get(&format!("{name}@{idx}")) {
                return Some(*val);
            }
            if let Some(Value::Int(len)) = model.get(&format!("{name}.len")) {
                if idx >= 0 && idx < *len {
                    let prefix = format!("{name}@");
                    for (k, v) in model {
                        if k.starts_with(&prefix) {
                            return Some(match v {
                                Value::Bool(_) => Value::Bool(false),
                                Value::Real(_) => Value::Real(Rational::zero()),
                                Value::Int(_) => Value::Int(0),
                            });
                        }
                    }
                    return Some(Value::Int(0));
                }
            }
            None
        }
        _ => None,
    }
}

fn eval_quantifier(
    kind: QuantifierKind,
    var: &str,
    start: &Term,
    end: &Term,
    body: &Term,
    model: &Model,
) -> Option<Value> {
    let Value::Int(s) = start.eval(model)? else {
        return None;
    };
    let Value::Int(e) = end.eval(model)? else {
        return None;
    };
    if s >= e {
        return Some(Value::Bool(kind == QuantifierKind::ForAll));
    }

    let mut witnesses = BTreeSet::new();
    witnesses.insert(s);
    if let Some(last) = e.checked_sub(1) {
        witnesses.insert(last);
    }
    witnesses.insert(0);
    for val in model.values() {
        if let Value::Int(v) = val {
            witnesses.insert(*v);
        }
    }

    let mut local_model = model.clone();
    for w in &witnesses {
        if *w >= s && *w < e {
            local_model.insert(var.to_string(), Value::Int(*w));
            if let Some(Value::Bool(b)) = body.eval(&local_model) {
                match (kind, b) {
                    (QuantifierKind::ForAll, false) => return Some(Value::Bool(false)),
                    (QuantifierKind::Exists, true) => return Some(Value::Bool(true)),
                    _ => {}
                }
            }
        }
    }

    let len = e.checked_sub(s)?;
    if len <= 256 {
        let mut saw_none = false;
        let mut cur = s;
        while cur < e {
            local_model.insert(var.to_string(), Value::Int(cur));
            match body.eval(&local_model) {
                Some(Value::Bool(b)) => match (kind, b) {
                    (QuantifierKind::ForAll, false) => return Some(Value::Bool(false)),
                    (QuantifierKind::Exists, true) => return Some(Value::Bool(true)),
                    _ => {}
                },
                _ => saw_none = true,
            }
            cur = cur.checked_add(1)?;
        }
        if saw_none {
            None
        } else {
            Some(Value::Bool(kind == QuantifierKind::ForAll))
        }
    } else {
        None
    }
}

/// Valor concreto asignado a una variable en un modelo SMT o en el intérprete.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Value {
    Int(i128),
    Real(Rational),
    Bool(bool),
}

/// Modelo concreto devuelto por un solver SMT.
pub type Model = BTreeMap<String, Value>;

/// Envuelve un identificador entre barras verticales `|...|` para SMT-LIB2.
pub fn quote_symbol(name: &str) -> String {
    let escaped = name.replace('|', "_");
    format!("|{escaped}|")
}

fn coerce_pair(
    a: &Term,
    sa: &Sort,
    b: &Term,
    sb: &Sort,
    sorts: &BTreeMap<String, Sort>,
) -> (String, String) {
    let a_s = a.to_smtlib(sorts);
    let b_s = b.to_smtlib(sorts);
    if matches!(sa, Sort::Real) && sb.is_int_like() {
        (a_s, format!("(to_real {b_s})"))
    } else if matches!(sb, Sort::Real) && sa.is_int_like() {
        (format!("(to_real {a_s})"), b_s)
    } else {
        (a_s, b_s)
    }
}

fn trunc_div_smt(a: &str, b: &str) -> String {
    format!(
        "(ite (= (>= {a} 0) (>= {b} 0)) (div (abs {a}) (abs {b})) (- (div (abs {a}) (abs {b}))))"
    )
}

fn push_and(out: &mut Vec<Term>, term: Term) {
    match term {
        Term::And(items) => out.extend(items),
        Term::Bool(true) => {}
        other => out.push(other),
    }
}

fn push_or(out: &mut Vec<Term>, term: Term) {
    match term {
        Term::Or(items) => out.extend(items),
        Term::Bool(false) => {}
        other => out.push(other),
    }
}

pub fn eval_arith(op: ArithOp, left: Value, right: Value) -> Option<Value> {
    match (left, right) {
        (Value::Int(a), Value::Int(b)) => match op {
            ArithOp::Add => Some(Value::Int(a.checked_add(b)?)),
            ArithOp::Sub => Some(Value::Int(a.checked_sub(b)?)),
            ArithOp::Mul => Some(Value::Int(a.checked_mul(b)?)),
            ArithOp::Div => {
                if b == 0 {
                    None
                } else {
                    Some(Value::Int(a.checked_div(b)?))
                }
            }
            ArithOp::Mod => {
                if b == 0 {
                    None
                } else {
                    Some(Value::Int(a.checked_rem(b)?))
                }
            }
        },
        (a, b) => {
            let ra = to_rational(a)?;
            let rb = to_rational(b)?;
            let r = match op {
                ArithOp::Add => ra.checked_add(&rb)?,
                ArithOp::Sub => ra.checked_sub(&rb)?,
                ArithOp::Mul => ra.checked_mul(&rb)?,
                ArithOp::Div => ra.checked_div(&rb)?,
                ArithOp::Mod => {
                    let q = ra.checked_div(&rb)?;
                    let trunc = if q.is_negative() {
                        q.ceil()?
                    } else {
                        q.floor()?
                    };
                    let prod = rb.checked_mul(&Rational::from_int(trunc))?;
                    ra.checked_sub(&prod)?
                }
            };
            Some(Value::Real(r))
        }
    }
}

pub fn eval_cmp(op: CmpOp, left: Value, right: Value) -> Option<Value> {
    match (left, right) {
        (Value::Bool(a), Value::Bool(b)) => match op {
            CmpOp::Eq => Some(Value::Bool(a == b)),
            CmpOp::Ne => Some(Value::Bool(a != b)),
            _ => None,
        },
        (Value::Int(a), Value::Int(b)) => Some(Value::Bool(apply_ord(op, a.cmp(&b)))),
        (a, b) => {
            let ra = to_rational(a)?;
            let rb = to_rational(b)?;
            let ord = ra.cmp_checked(&rb)?;
            Some(Value::Bool(apply_ord(op, ord)))
        }
    }
}

fn to_rational(v: Value) -> Option<Rational> {
    match v {
        Value::Int(i) => Some(Rational::from_int(i)),
        Value::Real(r) => Some(r),
        Value::Bool(_) => None,
    }
}

fn apply_ord(op: CmpOp, ord: Ordering) -> bool {
    match op {
        CmpOp::Eq => ord == Ordering::Equal,
        CmpOp::Ne => ord != Ordering::Equal,
        CmpOp::Lt => ord == Ordering::Less,
        CmpOp::Le => ord != Ordering::Greater,
        CmpOp::Gt => ord == Ordering::Greater,
        CmpOp::Ge => ord != Ordering::Less,
    }
}
