//! Hashing criptográfico determinista BLAKE3 y estimación de tokens (Sección 3.1).

use std::collections::BTreeSet;
use std::fmt::Write as _;

use blodus_hir::{HirModule, HirNode, NodeId};

/// Hash criptográfico BLAKE3 de 32 bytes asociado a un nodo del HIR/SMG.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct NodeHash([u8; 32]);

impl NodeHash {
    pub fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    pub fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    /// Devuelve la representación hexadecimal en minúsculas (64 caracteres).
    pub fn to_hex(&self) -> String {
        let mut out = String::with_capacity(64);
        for byte in &self.0 {
            let _ = write!(out, "{byte:02x}");
        }
        out
    }
}

fn frame(hasher: &mut blake3::Hasher, tag: &str, data: &[u8]) {
    hasher.update(&(tag.len() as u64).to_le_bytes());
    hasher.update(tag.as_bytes());
    hasher.update(&(data.len() as u64).to_le_bytes());
    hasher.update(data);
}

/// Calcula `H_interface(u) = BLAKE3(Sig(u) ‖ Contract(u))`, ignorando el cuerpo.
pub fn interface_hash(node: &HirNode) -> NodeHash {
    let mut hasher = blake3::Hasher::new_derive_key("blodus smg v1 interface");
    frame(&mut hasher, "sig", node.normalized_signature().as_bytes());
    frame(
        &mut hasher,
        "contract",
        node.normalized_contracts().as_bytes(),
    );
    NodeHash::from_bytes(*hasher.finalize().as_bytes())
}

/// Calcula el hash local del nodo (cuerpo + firma + contratos), sin dependencias.
pub fn local_hash(node: &HirNode) -> NodeHash {
    let mut hasher = blake3::Hasher::new_derive_key("blodus smg v1 local");
    frame(&mut hasher, "body", node.normalized_body().as_bytes());
    frame(&mut hasher, "sig", node.normalized_signature().as_bytes());
    frame(
        &mut hasher,
        "contract",
        node.normalized_contracts().as_bytes(),
    );
    NodeHash::from_bytes(*hasher.finalize().as_bytes())
}

/// Calcula `H(v) = BLAKE3(Norm(v_body) ‖ Sig(v) ‖ Contract(v) ‖ ⊕_{u ∈ Dep(v)} H_interface(u))`.
///
/// El combinador `⊕` se implementa como concatenación ordenada y etiquetada por `NodeId`
/// (no XOR, ya que XOR cancela hashes iguales y pierde información). Como solo incorpora
/// `H_interface(u)`, soporta recursión mutua sin ciclos de hashing.
pub fn node_hash(module: &HirModule, deps: &BTreeSet<NodeId>, node: &HirNode) -> NodeHash {
    let mut hasher = blake3::Hasher::new_derive_key("blodus smg v1 node");
    frame(&mut hasher, "body", node.normalized_body().as_bytes());
    frame(&mut hasher, "sig", node.normalized_signature().as_bytes());
    frame(
        &mut hasher,
        "contract",
        node.normalized_contracts().as_bytes(),
    );

    let resolved_deps: Vec<(&NodeId, &HirNode)> = deps
        .iter()
        .filter_map(|dep_id| module.get(dep_id).map(|dep_node| (dep_id, dep_node)))
        .collect();
    frame(
        &mut hasher,
        "dep_count",
        &(resolved_deps.len() as u64).to_le_bytes(),
    );

    for (dep_id, dep_node) in resolved_deps {
        let dep_iface = interface_hash(dep_node);
        frame(&mut hasher, "dep_id", dep_id.as_str().as_bytes());
        frame(&mut hasher, "dep_iface", dep_iface.as_bytes());
    }

    NodeHash::from_bytes(*hasher.finalize().as_bytes())
}

/// Estimación determinista de tokens aproximada (~4 caracteres por token).
pub fn estimate_tokens(text: &str) -> usize {
    text.chars().count().div_ceil(4)
}
