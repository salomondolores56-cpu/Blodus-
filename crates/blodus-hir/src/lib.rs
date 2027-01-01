//! Representación Intermedia de Alto Nivel (desugared) y verificador estático de efectos `uses(...)`.

pub mod effects;
pub mod escape;
pub mod hir;
pub mod lower;
pub mod typecheck;

#[cfg(test)]
mod tests;

use blodus_ast::{Diagnostic, Program};

pub use effects::{check_effects, resolve_callee};
pub use escape::check_escapes;
pub use hir::*;
pub use lower::{lower_expr, lower_program, LowerResult};
pub use typecheck::check_types;

/// Identificador canónico de este crate dentro del workspace.
pub const CRATE_NAME: &str = "blodus-hir";

/// Resultado combinado de rebajado AST -> HIR y verificación estática de efectos.
#[derive(Debug, Clone, PartialEq)]
pub struct HirCheckResult {
    pub module: HirModule,
    pub diagnostics: Vec<Diagnostic>,
}

impl HirCheckResult {
    pub fn is_ok(&self) -> bool {
        self.diagnostics.is_empty()
    }
}

/// Ejecuta `lower_program` seguido de `check_effects`, `check_types` y `check_escapes` sobre un `Program` parseado.
pub fn lower_and_check(program: &Program) -> HirCheckResult {
    let mut lowered = lower_program(program);
    let effect_diags = check_effects(&lowered.module);
    lowered.diagnostics.extend(effect_diags);
    let type_diags = check_types(&lowered.module);
    lowered.diagnostics.extend(type_diags);
    let escape_diags = check_escapes(&lowered.module);
    lowered.diagnostics.extend(escape_diags);
    HirCheckResult {
        module: lowered.module,
        diagnostics: lowered.diagnostics,
    }
}
