//! Verificador estático del sistema explícito de efectos `uses(...)`.

use blodus_ast::{Diagnostic, DiagnosticPhase};

use crate::hir::{
    EffectSet, HirBlock, HirExpr, HirExprKind, HirMatchArmBody, HirModule, HirNodeKind,
    HirStmtKind, NodeId,
};

/// Resuelve el `NodeId` declarado de una expresión invocada (`callee`), si existe en el módulo.
pub fn resolve_callee(
    module: &HirModule,
    caller_module: Option<&str>,
    callee: &HirExpr,
) -> Option<NodeId> {
    match &callee.kind {
        HirExprKind::Path(segments) => {
            let candidate = NodeId::new(segments.join("::"));
            module.nodes.contains_key(&candidate).then_some(candidate)
        }
        HirExprKind::Ident(name) => {
            if let Some(mod_name) = caller_module {
                let qualified = NodeId::new(format!("{mod_name}::{name}"));
                if module.nodes.contains_key(&qualified) {
                    return Some(qualified);
                }
            }
            let top_level = NodeId::new(name.as_str());
            module.nodes.contains_key(&top_level).then_some(top_level)
        }
        _ => None,
    }
}

/// Verifica estáticamente que ningún nodo invoque efectos no declarados en su cláusula `uses(...)`
/// y que los sistemas deterministas no declaren el efecto `clock`.
pub fn check_effects(module: &HirModule) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();

    for id in &module.order {
        let Some(node) = module.nodes.get(id) else {
            continue;
        };
        let caller_mod = node.hot_module.as_deref();

        match &node.kind {
            HirNodeKind::Function(func) => {
                let mut for_bindings = Vec::new();
                check_block(
                    module,
                    &node.id,
                    caller_mod,
                    &func.effects,
                    &func.body,
                    &mut for_bindings,
                    &mut diagnostics,
                );
            }
            HirNodeKind::System(sys) => {
                if sys.effects.contains("clock") {
                    diagnostics.push(
                        Diagnostic::error(
                            DiagnosticPhase::Hir,
                            "E3003",
                            node.span.clone(),
                            format!(
                                "El efecto 'clock' está prohibido en el 'system' determinista '{}'",
                                node.id
                            ),
                        )
                        .with_node_id(node.id.as_str()),
                    );
                }
                let mut for_bindings = Vec::new();
                check_block(
                    module,
                    &node.id,
                    caller_mod,
                    &sys.effects,
                    &sys.body,
                    &mut for_bindings,
                    &mut diagnostics,
                );
            }
            HirNodeKind::Type(_)
            | HirNodeKind::Struct(_)
            | HirNodeKind::Enum(_)
            | HirNodeKind::Component(_) => {}
        }
    }

    diagnostics
}

fn check_block(
    module: &HirModule,
    caller_id: &NodeId,
    caller_mod: Option<&str>,
    caller_effects: &EffectSet,
    block: &HirBlock,
    for_bindings: &mut Vec<String>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    for stmt in &block.stmts {
        match &stmt.kind {
            HirStmtKind::Let { value, .. } => {
                check_expr(
                    module,
                    caller_id,
                    caller_mod,
                    caller_effects,
                    value,
                    for_bindings,
                    diagnostics,
                );
            }
            HirStmtKind::Assign { target, value } => {
                if let HirExprKind::Ident(name) = &target.kind {
                    if for_bindings.iter().any(|b| b == name) {
                        diagnostics.push(
                            Diagnostic::error(
                                DiagnosticPhase::Hir,
                                "E3004",
                                stmt.span.clone(),
                                format!(
                                    "No se puede reasignar la variable inmutable de bucle 'for' '{name}'"
                                ),
                            )
                            .with_node_id(caller_id.as_str()),
                        );
                    }
                }
                check_expr(
                    module,
                    caller_id,
                    caller_mod,
                    caller_effects,
                    target,
                    for_bindings,
                    diagnostics,
                );
                check_expr(
                    module,
                    caller_id,
                    caller_mod,
                    caller_effects,
                    value,
                    for_bindings,
                    diagnostics,
                );
            }
            HirStmtKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                check_expr(
                    module,
                    caller_id,
                    caller_mod,
                    caller_effects,
                    condition,
                    for_bindings,
                    diagnostics,
                );
                check_block(
                    module,
                    caller_id,
                    caller_mod,
                    caller_effects,
                    then_branch,
                    for_bindings,
                    diagnostics,
                );
                if let Some(els) = else_branch {
                    check_block(
                        module,
                        caller_id,
                        caller_mod,
                        caller_effects,
                        els,
                        for_bindings,
                        diagnostics,
                    );
                }
            }
            HirStmtKind::While {
                condition, body, ..
            } => {
                check_expr(
                    module,
                    caller_id,
                    caller_mod,
                    caller_effects,
                    condition,
                    for_bindings,
                    diagnostics,
                );
                check_block(
                    module,
                    caller_id,
                    caller_mod,
                    caller_effects,
                    body,
                    for_bindings,
                    diagnostics,
                );
            }
            HirStmtKind::For {
                binding,
                start,
                end,
                body,
                ..
            } => {
                check_expr(
                    module,
                    caller_id,
                    caller_mod,
                    caller_effects,
                    start,
                    for_bindings,
                    diagnostics,
                );
                check_expr(
                    module,
                    caller_id,
                    caller_mod,
                    caller_effects,
                    end,
                    for_bindings,
                    diagnostics,
                );
                for_bindings.push(binding.clone());
                check_block(
                    module,
                    caller_id,
                    caller_mod,
                    caller_effects,
                    body,
                    for_bindings,
                    diagnostics,
                );
                for_bindings.pop();
            }
            HirStmtKind::ParallelFor { body, .. } => {
                check_block(
                    module,
                    caller_id,
                    caller_mod,
                    caller_effects,
                    body,
                    for_bindings,
                    diagnostics,
                );
            }
            HirStmtKind::Arena {
                name,
                capacity,
                body,
            } => {
                if !caller_effects.contains("alloc") {
                    let message = format!(
                        "'{caller_id}' declara {} pero usa un bloque 'arena {name}' que requiere 'alloc'",
                        caller_effects.canonical_string()
                    );
                    diagnostics.push(
                        Diagnostic::error(
                            DiagnosticPhase::Hir,
                            "E3001",
                            stmt.span.clone(),
                            message,
                        )
                        .with_node_id(caller_id.as_str()),
                    );
                }
                if let Some(cap) = capacity {
                    check_expr(
                        module,
                        caller_id,
                        caller_mod,
                        caller_effects,
                        cap,
                        for_bindings,
                        diagnostics,
                    );
                }
                check_block(
                    module,
                    caller_id,
                    caller_mod,
                    caller_effects,
                    body,
                    for_bindings,
                    diagnostics,
                );
            }
            HirStmtKind::Return(Some(expr)) | HirStmtKind::Expr(expr) => {
                check_expr(
                    module,
                    caller_id,
                    caller_mod,
                    caller_effects,
                    expr,
                    for_bindings,
                    diagnostics,
                );
            }
            HirStmtKind::Return(None) => {}
        }
    }
}

fn check_expr(
    module: &HirModule,
    caller_id: &NodeId,
    caller_mod: Option<&str>,
    caller_effects: &EffectSet,
    expr: &HirExpr,
    for_bindings: &mut Vec<String>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    match &expr.kind {
        HirExprKind::Call { callee, args } => {
            if let Some(target_id) = resolve_callee(module, caller_mod, callee) {
                if let Some(target_effects) = node_effects(module, &target_id) {
                    let missing = target_effects.missing_from(caller_effects);
                    if !missing.is_empty() {
                        let missing_list = missing
                            .iter()
                            .map(|e| format!("'{e}'"))
                            .collect::<Vec<_>>()
                            .join(", ");
                        let message = format!(
                            "'{caller_id}' declara {} pero invoca a '{target_id}' que requiere {missing_list}",
                            caller_effects.canonical_string()
                        );
                        diagnostics.push(
                            Diagnostic::error(
                                DiagnosticPhase::Hir,
                                "E3001",
                                expr.span.clone(),
                                message,
                            )
                            .with_node_id(caller_id.as_str()),
                        );
                    }
                }
            } else if let HirExprKind::Ident(name) = &callee.kind {
                if is_io_builtin(name) && !caller_effects.contains("io") {
                    let message = format!(
                        "'{caller_id}' declara {} pero invoca al builtin de E/S '{name}' que requiere 'io'",
                        caller_effects.canonical_string()
                    );
                    diagnostics.push(
                        Diagnostic::error(
                            DiagnosticPhase::Hir,
                            "E3001",
                            expr.span.clone(),
                            message,
                        )
                        .with_node_id(caller_id.as_str()),
                    );
                } else if is_alloc_builtin(name) && !caller_effects.contains("alloc") {
                    let message = format!(
                        "'{caller_id}' declara {} pero invoca al builtin de arena '{name}' que requiere 'alloc'",
                        caller_effects.canonical_string()
                    );
                    diagnostics.push(
                        Diagnostic::error(
                            DiagnosticPhase::Hir,
                            "E3001",
                            expr.span.clone(),
                            message,
                        )
                        .with_node_id(caller_id.as_str()),
                    );
                }
            }

            check_expr(
                module,
                caller_id,
                caller_mod,
                caller_effects,
                callee,
                for_bindings,
                diagnostics,
            );
            for arg in args {
                check_expr(
                    module,
                    caller_id,
                    caller_mod,
                    caller_effects,
                    arg,
                    for_bindings,
                    diagnostics,
                );
            }
        }
        HirExprKind::Unary { expr, .. } => {
            check_expr(
                module,
                caller_id,
                caller_mod,
                caller_effects,
                expr,
                for_bindings,
                diagnostics,
            );
        }
        HirExprKind::Binary { left, right, .. } => {
            check_expr(
                module,
                caller_id,
                caller_mod,
                caller_effects,
                left,
                for_bindings,
                diagnostics,
            );
            check_expr(
                module,
                caller_id,
                caller_mod,
                caller_effects,
                right,
                for_bindings,
                diagnostics,
            );
        }
        HirExprKind::FieldAccess { object, .. } => {
            check_expr(
                module,
                caller_id,
                caller_mod,
                caller_effects,
                object,
                for_bindings,
                diagnostics,
            );
        }
        HirExprKind::ArrayLit(elems) => {
            for elem in elems {
                check_expr(
                    module,
                    caller_id,
                    caller_mod,
                    caller_effects,
                    elem,
                    for_bindings,
                    diagnostics,
                );
            }
        }
        HirExprKind::Index { object, index } => {
            check_expr(
                module,
                caller_id,
                caller_mod,
                caller_effects,
                object,
                for_bindings,
                diagnostics,
            );
            check_expr(
                module,
                caller_id,
                caller_mod,
                caller_effects,
                index,
                for_bindings,
                diagnostics,
            );
        }
        HirExprKind::Range { start, end } => {
            check_expr(
                module,
                caller_id,
                caller_mod,
                caller_effects,
                start,
                for_bindings,
                diagnostics,
            );
            check_expr(
                module,
                caller_id,
                caller_mod,
                caller_effects,
                end,
                for_bindings,
                diagnostics,
            );
        }
        HirExprKind::Quantifier { domain, body, .. } => {
            check_expr(
                module,
                caller_id,
                caller_mod,
                caller_effects,
                domain,
                for_bindings,
                diagnostics,
            );
            check_expr(
                module,
                caller_id,
                caller_mod,
                caller_effects,
                body,
                for_bindings,
                diagnostics,
            );
        }
        HirExprKind::StructLit { fields, .. } => {
            for field in fields {
                check_expr(
                    module,
                    caller_id,
                    caller_mod,
                    caller_effects,
                    &field.value,
                    for_bindings,
                    diagnostics,
                );
            }
        }
        HirExprKind::Match { scrutinee, arms } => {
            check_expr(
                module,
                caller_id,
                caller_mod,
                caller_effects,
                scrutinee,
                for_bindings,
                diagnostics,
            );
            for arm in arms {
                match &arm.body {
                    HirMatchArmBody::Expr(e) => {
                        check_expr(
                            module,
                            caller_id,
                            caller_mod,
                            caller_effects,
                            e,
                            for_bindings,
                            diagnostics,
                        );
                    }
                    HirMatchArmBody::Block(b) => {
                        check_block(
                            module,
                            caller_id,
                            caller_mod,
                            caller_effects,
                            b,
                            for_bindings,
                            diagnostics,
                        );
                    }
                }
            }
        }
        HirExprKind::Try { expr } => {
            check_expr(
                module,
                caller_id,
                caller_mod,
                caller_effects,
                expr,
                for_bindings,
                diagnostics,
            );
        }
        HirExprKind::IntLit(_)
        | HirExprKind::FloatLit(_)
        | HirExprKind::BoolLit(_)
        | HirExprKind::StringLit(_)
        | HirExprKind::Ident(_)
        | HirExprKind::Path(_) => {}
    }
}

fn is_io_builtin(name: &str) -> bool {
    matches!(name, "print_int" | "print_str" | "println" | "println_int")
}

fn is_alloc_builtin(name: &str) -> bool {
    matches!(
        name,
        "arena_alloc_array" | "arena_clone_str" | "arena_concat_str"
    )
}

fn node_effects<'a>(module: &'a HirModule, id: &NodeId) -> Option<&'a EffectSet> {
    let node = module.nodes.get(id)?;
    match &node.kind {
        HirNodeKind::Function(f) => Some(&f.effects),
        HirNodeKind::System(s) => Some(&s.effects),
        HirNodeKind::Type(_)
        | HirNodeKind::Struct(_)
        | HirNodeKind::Enum(_)
        | HirNodeKind::Component(_) => None,
    }
}
