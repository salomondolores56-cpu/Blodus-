//! Grafo semántico de dependencias (`Dep(v)` y `Callers(v)`), uniendo llamadas y tipos.

use std::collections::{BTreeMap, BTreeSet};

use blodus_ast::BaseType;
use blodus_hir::{HirModule, HirNode, HirNodeKind, NodeId};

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
    let mut check_type = |type_name: &str| {
        if let Some(target) = resolve_type_node(module, caller_mod, type_name) {
            out.insert(target);
        }
    };

    match &node.kind {
        HirNodeKind::Function(f) => {
            for p in &f.params {
                check_type(&p.ty.name);
            }
            if let Some(ret) = &f.return_type {
                check_type(&ret.name);
            }
        }
        HirNodeKind::System(s) => {
            for p in &s.params {
                check_type(&p.ty.name);
            }
            for q in &s.query {
                check_type(&q.component);
            }
        }
        HirNodeKind::Type(t) => match &t.base_type {
            BaseType::Named(base) => check_type(base),
            BaseType::Struct(fields) => {
                for field in fields {
                    check_type(&field.ty.name);
                }
            }
        },
        HirNodeKind::Component(c) => {
            for field in &c.fields {
                check_type(&field.ty.name);
            }
        }
    }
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
        Some(HirNodeKind::Type(_) | HirNodeKind::Component(_))
    )
}
