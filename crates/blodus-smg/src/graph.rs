//! Grafo semántico de dependencias (`Dep(v)` y `Callers(v)`), uniendo llamadas y tipos.

use std::collections::{BTreeMap, BTreeSet};

use blodus_ast::{BaseType, PatternKind};
use blodus_hir::{
    lower_expr, HirBlock, HirExpr, HirExprKind, HirMatchArmBody, HirModule, HirNode, HirNodeKind,
    HirStmtKind, NodeId,
};

/// Dependencias semánticas directas y usuarios inversos de cada nodo del HIR.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct SemanticDeps {
    pub deps: BTreeMap<NodeId, BTreeSet<NodeId>>,
    pub users: BTreeMap<NodeId, BTreeSet<NodeId>>,
}

impl SemanticDeps {
    pub fn deps_of(&self, id: &NodeId) -> BTreeSet<NodeId> {
        self.deps.get(id).cloned().unwrap_or_default()
    }

    pub fn users_of(&self, id: &NodeId) -> BTreeSet<NodeId> {
        self.users.get(id).cloned().unwrap_or_default()
    }
}

/// Construye `Dep(v)` y su inverso `Callers(v)` combinando:
/// - llamadas en cuerpos y contratos (calculadas por `blodus-hir`), y
/// - referencias a tipos/componentes declarados (parámetros, retorno, `query`, campos y alias).
pub fn build_semantic_deps(module: &HirModule) -> SemanticDeps {
    let mut deps: BTreeMap<NodeId, BTreeSet<NodeId>> = BTreeMap::new();
    let mut users: BTreeMap<NodeId, BTreeSet<NodeId>> = BTreeMap::new();

    for id in &module.order {
        deps.entry(id.clone()).or_default();
        users.entry(id.clone()).or_default();
    }

    for id in &module.order {
        let Some(node) = module.get(id) else {
            continue;
        };
        let mut node_deps = module.dependencies_of(id);
        collect_type_refs(module, node, &mut node_deps);

        for dep in &node_deps {
            users.entry(dep.clone()).or_default().insert(id.clone());
        }
        deps.insert(id.clone(), node_deps);
    }

    SemanticDeps { deps, users }
}

fn collect_type_refs(module: &HirModule, node: &HirNode, out: &mut BTreeSet<NodeId>) {
    let caller_mod = node.hot_module.as_deref();

    match &node.kind {
        HirNodeKind::Function(f) => {
            for p in &f.params {
                collect_type_expr_refs(module, caller_mod, &p.ty, out);
            }
            if let Some(ret) = &f.return_type {
                collect_type_expr_refs(module, caller_mod, ret, out);
            }
            for c in &f.contracts {
                collect_expr_type_refs(module, caller_mod, &c.expr, out);
            }
            collect_block_type_refs(module, caller_mod, &f.body, out);
        }
        HirNodeKind::System(s) => {
            for p in &s.params {
                collect_type_expr_refs(module, caller_mod, &p.ty, out);
            }
            for q in &s.query {
                if let Some(target) = resolve_type_node(module, caller_mod, &q.component) {
                    out.insert(target);
                }
            }
            for c in &s.contracts {
                collect_expr_type_refs(module, caller_mod, &c.expr, out);
            }
            collect_block_type_refs(module, caller_mod, &s.body, out);
        }
        HirNodeKind::Type(t) => {
            match &t.base_type {
                BaseType::Named(base) => {
                    if let Some(target) = resolve_type_node(module, caller_mod, base) {
                        out.insert(target);
                    }
                }
                BaseType::Struct(fields) => {
                    for field in fields {
                        collect_type_expr_refs(module, caller_mod, &field.ty, out);
                    }
                }
            }
            if let Some(r) = &t.refinement {
                collect_expr_type_refs(module, caller_mod, r, out);
            }
        }
        HirNodeKind::Struct(s) => {
            for field in &s.fields {
                collect_type_expr_refs(module, caller_mod, &field.ty, out);
            }
        }
        HirNodeKind::Enum(e) => {
            for variant in &e.variants {
                for fty in &variant.fields {
                    collect_type_expr_refs(module, caller_mod, fty, out);
                }
            }
        }
        HirNodeKind::Component(c) => {
            for field in &c.fields {
                collect_type_expr_refs(module, caller_mod, &field.ty, out);
            }
        }
    }
}

fn collect_block_type_refs(
    module: &HirModule,
    caller_mod: Option<&str>,
    block: &HirBlock,
    out: &mut BTreeSet<NodeId>,
) {
    for stmt in &block.stmts {
        match &stmt.kind {
            HirStmtKind::Let { ty, value, .. } => {
                if let Some(t) = ty {
                    collect_type_expr_refs(module, caller_mod, t, out);
                }
                collect_expr_type_refs(module, caller_mod, value, out);
            }
            HirStmtKind::Assign { target, value } => {
                collect_expr_type_refs(module, caller_mod, target, out);
                collect_expr_type_refs(module, caller_mod, value, out);
            }
            HirStmtKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                collect_expr_type_refs(module, caller_mod, condition, out);
                collect_block_type_refs(module, caller_mod, then_branch, out);
                if let Some(els) = else_branch {
                    collect_block_type_refs(module, caller_mod, els, out);
                }
            }
            HirStmtKind::While {
                condition,
                invariants,
                decreases,
                body,
            } => {
                collect_expr_type_refs(module, caller_mod, condition, out);
                for inv in invariants {
                    collect_expr_type_refs(module, caller_mod, inv, out);
                }
                if let Some(dec) = decreases {
                    collect_expr_type_refs(module, caller_mod, dec, out);
                }
                collect_block_type_refs(module, caller_mod, body, out);
            }
            HirStmtKind::For {
                start,
                end,
                invariants,
                decreases,
                body,
                ..
            } => {
                collect_expr_type_refs(module, caller_mod, start, out);
                collect_expr_type_refs(module, caller_mod, end, out);
                for inv in invariants {
                    collect_expr_type_refs(module, caller_mod, inv, out);
                }
                if let Some(dec) = decreases {
                    collect_expr_type_refs(module, caller_mod, dec, out);
                }
                collect_block_type_refs(module, caller_mod, body, out);
            }
            HirStmtKind::ParallelFor { body, .. } => {
                collect_block_type_refs(module, caller_mod, body, out);
            }
            HirStmtKind::Arena { capacity, body, .. } => {
                if let Some(cap) = capacity {
                    collect_expr_type_refs(module, caller_mod, cap, out);
                }
                collect_block_type_refs(module, caller_mod, body, out);
            }
            HirStmtKind::Return(Some(expr)) | HirStmtKind::Expr(expr) => {
                collect_expr_type_refs(module, caller_mod, expr, out);
            }
            HirStmtKind::Return(None) => {}
        }
    }
}

fn collect_expr_type_refs(
    module: &HirModule,
    caller_mod: Option<&str>,
    expr: &HirExpr,
    out: &mut BTreeSet<NodeId>,
) {
    match &expr.kind {
        HirExprKind::StructLit { path, fields } => {
            if let Some(target) = resolve_path_type_node(module, caller_mod, path) {
                out.insert(target);
            }
            for f in fields {
                collect_expr_type_refs(module, caller_mod, &f.value, out);
            }
        }
        HirExprKind::Path(segs) => {
            if segs.len() >= 2 {
                if let Some(target) =
                    resolve_path_type_node(module, caller_mod, &segs[..segs.len() - 1])
                {
                    out.insert(target);
                }
            }
        }
        HirExprKind::Call { callee, args } => {
            collect_expr_type_refs(module, caller_mod, callee, out);
            for arg in args {
                collect_expr_type_refs(module, caller_mod, arg, out);
            }
        }
        HirExprKind::Match { scrutinee, arms } => {
            collect_expr_type_refs(module, caller_mod, scrutinee, out);
            for arm in arms {
                if let PatternKind::Variant { path, .. } = &arm.pattern.kind {
                    if path.len() >= 2 {
                        if let Some(target) =
                            resolve_path_type_node(module, caller_mod, &path[..path.len() - 1])
                        {
                            out.insert(target);
                        }
                    }
                }
                match &arm.body {
                    HirMatchArmBody::Expr(e) => collect_expr_type_refs(module, caller_mod, e, out),
                    HirMatchArmBody::Block(b) => {
                        collect_block_type_refs(module, caller_mod, b, out)
                    }
                }
            }
        }
        HirExprKind::Unary { expr, .. } => collect_expr_type_refs(module, caller_mod, expr, out),
        HirExprKind::Binary { left, right, .. } => {
            collect_expr_type_refs(module, caller_mod, left, out);
            collect_expr_type_refs(module, caller_mod, right, out);
        }
        HirExprKind::FieldAccess { object, .. } => {
            collect_expr_type_refs(module, caller_mod, object, out);
        }
        HirExprKind::ArrayLit(elems) => {
            for elem in elems {
                collect_expr_type_refs(module, caller_mod, elem, out);
            }
        }
        HirExprKind::Index { object, index } => {
            collect_expr_type_refs(module, caller_mod, object, out);
            collect_expr_type_refs(module, caller_mod, index, out);
        }
        HirExprKind::Range { start, end } => {
            collect_expr_type_refs(module, caller_mod, start, out);
            collect_expr_type_refs(module, caller_mod, end, out);
        }
        HirExprKind::Quantifier { domain, body, .. } => {
            collect_expr_type_refs(module, caller_mod, domain, out);
            collect_expr_type_refs(module, caller_mod, body, out);
        }
        HirExprKind::Try { expr } => {
            collect_expr_type_refs(module, caller_mod, expr, out);
        }
        HirExprKind::IntLit(_)
        | HirExprKind::FloatLit(_)
        | HirExprKind::BoolLit(_)
        | HirExprKind::StringLit(_)
        | HirExprKind::Ident(_) => {}
    }
}

fn collect_type_expr_refs(
    module: &HirModule,
    caller_mod: Option<&str>,
    ty: &blodus_ast::TypeExpr,
    out: &mut BTreeSet<NodeId>,
) {
    if let Some(r) = &ty.refinement {
        let hir_r = lower_expr(r);
        collect_expr_type_refs(module, caller_mod, &hir_r, out);
    }
    for arg in &ty.type_args {
        collect_type_expr_refs(module, caller_mod, arg, out);
    }
    if let Some(elem) = ty.slice_elem() {
        collect_type_expr_refs(module, caller_mod, elem, out);
    } else if let Some(target) = resolve_type_node(module, caller_mod, &ty.name) {
        out.insert(target);
    }
}

fn resolve_path_type_node(
    module: &HirModule,
    caller_mod: Option<&str>,
    path: &[String],
) -> Option<NodeId> {
    if path.is_empty() {
        return None;
    }
    if path.len() == 1 {
        return resolve_type_node(module, caller_mod, &path[0]);
    }
    let joined = NodeId::new(path.join("::"));
    if is_type_or_component(module, &joined) {
        return Some(joined);
    }
    None
}

fn resolve_type_node(module: &HirModule, caller_mod: Option<&str>, name: &str) -> Option<NodeId> {
    if let Some(mod_name) = caller_mod {
        let qualified = NodeId::new(format!("{mod_name}::{name}"));
        if is_type_or_component(module, &qualified) {
            return Some(qualified);
        }
    }
    let top_level = NodeId::new(name);
    if is_type_or_component(module, &top_level) {
        return Some(top_level);
    }
    None
}

fn is_type_or_component(module: &HirModule, id: &NodeId) -> bool {
    matches!(
        module.get(id).map(|n| &n.kind),
        Some(
            HirNodeKind::Type(_)
                | HirNodeKind::Struct(_)
                | HirNodeKind::Enum(_)
                | HirNodeKind::Component(_)
        )
    )
}
