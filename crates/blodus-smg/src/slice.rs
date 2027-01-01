//! Algoritmo de Context Slicing (`blodusc slice <node_id>`, Sección 3.1).

use blodus_ast::write_json_string;
use blodus_hir::{HirModule, HirNode, HirNodeKind};

use crate::hash::estimate_tokens;

/// Contexto mínimo `S(v) = { v_full } ∪ { u_sig+contract | u ∈ Dep(v) ∪ Callers(v) }`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ContextSlice {
    pub target_node_id: String,
    pub target_source: String,
    pub dependency_contracts: Vec<String>,
    pub estimated_tokens: usize,
}

impl ContextSlice {
    /// Construye un `ContextSlice` y calcula automáticamente `estimated_tokens`.
    pub fn build(
        target_node_id: String,
        target_source: String,
        dependency_contracts: Vec<String>,
    ) -> Self {
        let mut slice = Self {
            target_node_id,
            target_source,
            dependency_contracts,
            estimated_tokens: 0,
        };
        slice.estimated_tokens = estimate_tokens(&slice.render());
        slice
    }

    /// Renderiza el slice como texto compacto listo para enviar a un agente de IA.
    pub fn render(&self) -> String {
        let mut out = String::new();
        out.push_str("// blodusc slice: ");
        out.push_str(&self.target_node_id);
        out.push('\n');
        out.push_str(&self.target_source);
        out.push('\n');

        if !self.dependency_contracts.is_empty() {
            out.push_str("\n// Interfaces (firma + contratos, sin cuerpo):\n");
            for (i, contract) in self.dependency_contracts.iter().enumerate() {
                if i > 0 {
                    out.push('\n');
                }
                out.push_str(contract);
                out.push('\n');
            }
        }

        out
    }

    /// Serializa el slice como JSON compacto y determinista.
    pub fn to_json(&self) -> String {
        let mut out = String::new();
        out.push('{');

        write_json_string("target_node_id", &mut out);
        out.push(':');
        write_json_string(&self.target_node_id, &mut out);
        out.push(',');

        write_json_string("target_source", &mut out);
        out.push(':');
        write_json_string(&self.target_source, &mut out);
        out.push(',');

        write_json_string("dependency_contracts", &mut out);
        out.push_str(":[");
        for (i, contract) in self.dependency_contracts.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            write_json_string(contract, &mut out);
        }
        out.push_str("],");

        write_json_string("estimated_tokens", &mut out);
        out.push(':');
        out.push_str(&self.estimated_tokens.to_string());

        out.push('}');
        out
    }
}

/// Extrae el código fuente completo de un nodo `v`, con respaldo normalizado si no hay fuente.
pub(crate) fn extract_full_source(
    node: &HirNode,
    sources: &std::collections::BTreeMap<String, String>,
) -> String {
    if let Some(src) = sources.get(&node.span.file) {
        if let Some(slice) = src.get(node.span.start..node.span.end) {
            return slice.to_string();
        }
    }
    let sig = node.normalized_signature();
    let contracts = node.normalized_contracts();
    let body = node.normalized_body();
    let mut parts = vec![sig];
    if !contracts.is_empty() {
        parts.push(contracts);
    }
    if !body.is_empty() {
        parts.push(body);
    }
    parts.join("\n")
}

/// Extrae únicamente la firma y contratos (stub sin cuerpo) de un nodo adyacente `u`.
pub(crate) fn extract_interface_stub(
    _module: &HirModule,
    node: &HirNode,
    sources: &std::collections::BTreeMap<String, String>,
) -> String {
    if let Some(src) = sources.get(&node.span.file) {
        match &node.kind {
            HirNodeKind::Function(f) => {
                if let Some(header) = src.get(node.span.start..f.body.span.start) {
                    return format!("{} {{ ... }}", header.trim_end());
                }
            }
            HirNodeKind::System(s) => {
                if let Some(header) = src.get(node.span.start..s.body.span.start) {
                    return format!("{} {{ ... }}", header.trim_end());
                }
            }
            HirNodeKind::Type(_)
            | HirNodeKind::Struct(_)
            | HirNodeKind::Enum(_)
            | HirNodeKind::Component(_) => {
                if let Some(full) = src.get(node.span.start..node.span.end) {
                    return full.to_string();
                }
            }
        }
    }

    let sig = node.normalized_signature();
    let contracts = node.normalized_contracts();
    if contracts.is_empty() {
        sig
    } else {
        format!("{sig}\n{contracts}")
    }
}
