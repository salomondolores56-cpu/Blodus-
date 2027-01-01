//! Backends SMT intercambiables: driver Z3 vía SMT-LIB2 y solver exacto integrado.

pub mod builtin;
pub mod z3;

use std::collections::BTreeMap;

use crate::term::{quote_symbol, Model, Sort, Term};

pub use builtin::BuiltinSolver;
pub use z3::{parse_z3_response, Z3ProcessSolver};

/// Resultado de consultar satisfacibilidad en un backend SMT.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SatResult {
    Unsat,
    Sat(Model),
    Unknown(String),
}

/// Consulta SMT autocontenida con los sorts de variables y la fórmula objetivo.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SmtQuery {
    pub sorts: BTreeMap<String, Sort>,
    pub formula: Term,
}

impl SmtQuery {
    pub fn new(sorts: BTreeMap<String, Sort>, formula: Term) -> Self {
        Self { sorts, formula }
    }

    /// Emite la consulta en formato estándar SMT-LIB2.
    pub fn to_smtlib2(&self) -> String {
        let mut out = String::new();
        out.push_str("(set-option :produce-models true)\n");
        out.push_str("(set-logic ALL)\n");

        let mut vars = self.formula.free_vars();
        for name in self.sorts.keys() {
            if !name.contains('#') {
                vars.insert(name.clone());
            }
        }

        let mut declared = std::collections::BTreeSet::new();
        let mut get_val_vars = std::collections::BTreeSet::new();
        let mut array_len_asserts = Vec::new();

        for var in &vars {
            let sort = self.sorts.get(var).unwrap_or(&Sort::Int);
            if declared.insert(var.clone()) {
                out.push_str(&format!(
                    "(declare-const {} {})\n",
                    quote_symbol(var),
                    sort.to_smtlib()
                ));
            }
            get_val_vars.insert(var.clone());
            if matches!(sort, Sort::Array(_)) {
                let len_name = format!("{var}.len");
                if declared.insert(len_name.clone()) {
                    out.push_str(&format!(
                        "(declare-const {} Int)\n",
                        quote_symbol(&len_name)
                    ));
                    array_len_asserts
                        .push(format!("(assert (>= {} 0))\n", quote_symbol(&len_name)));
                }
                if !var.contains('#') {
                    get_val_vars.insert(len_name);
                }
            }
        }

        for a in array_len_asserts {
            out.push_str(&a);
        }

        out.push_str(&format!(
            "(assert {})\n",
            self.formula.to_smtlib(&self.sorts)
        ));
        out.push_str("(check-sat)\n");

        if !get_val_vars.is_empty() {
            let quoted: Vec<_> = get_val_vars.iter().map(|v| quote_symbol(v)).collect();
            out.push_str(&format!("(get-value ({}))\n", quoted.join(" ")));
        }

        out
    }
}

/// Interfaz común para backends SMT.
pub trait SmtBackend {
    fn name(&self) -> &'static str;
    fn check(&self, query: &SmtQuery) -> SatResult;
}

/// Selecciona automáticamente el backend SMT disponible:
/// - `BLODUS_SMT=builtin` fuerza el solver exacto integrado.
/// - Si se detecta un ejecutable Z3 (`BLODUS_Z3` o `z3` en `PATH`), usa el driver SMT-LIB2.
/// - En caso contrario, recurre a `BuiltinSolver` para mantener compatibilidad multiplataforma.
pub fn auto_backend() -> Box<dyn SmtBackend> {
    if std::env::var("BLODUS_SMT").as_deref() == Ok("builtin") {
        return Box::new(BuiltinSolver);
    }
    if let Some(z3_solver) = Z3ProcessSolver::detect() {
        return Box::new(z3_solver);
    }
    Box::new(BuiltinSolver)
}
