//! Grafo de Memoria Semántica (BLAKE3, persistencia `redb` y Context Slicing) de Blodus.

pub mod error;
pub mod graph;
pub mod hash;
pub mod slice;
pub mod store;

#[cfg(test)]
mod tests;

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use blodus_hir::{HirModule, NodeId};

pub use error::SmgError;
pub use graph::{build_semantic_deps, SemanticDeps};
pub use hash::{estimate_tokens, interface_hash, local_hash, node_hash, NodeHash};
pub use slice::ContextSlice;
pub use store::NodeRecord;

use slice::{extract_full_source, extract_interface_stub};
use store::RedbStore;

/// Identificador canónico de este crate dentro del workspace.
pub const CRATE_NAME: &str = "blodus-smg";

/// Interfaz oficial del Grafo de Memoria Semántica (Sección 4.2 del Blueprint).
pub trait SemanticMemoryGraph {
    fn compute_diff(&mut self, hir: &HirModule) -> Vec<NodeId>;
    fn is_verified_cached(&self, node_id: &NodeId, hash: &NodeHash) -> bool;
    fn mark_verified(&mut self, node_id: NodeId, hash: NodeHash);
    fn export_slice(&self, node_id: &NodeId) -> Result<ContextSlice, SmgError>;
}

/// Clasificación detallada de los cambios detectados entre dos snapshots del HIR.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct DiffReport {
    pub added: Vec<NodeId>,
    pub body_changed: Vec<NodeId>,
    pub interface_changed: Vec<NodeId>,
    pub invalidated_by_dependency: Vec<NodeId>,
    pub removed: Vec<NodeId>,
}

impl DiffReport {
    /// Devuelve los nodos que requieren reverificación (sin incluir `removed`).
    pub fn changed(&self) -> Vec<NodeId> {
        let mut seen = BTreeSet::new();
        let mut out = Vec::new();
        for id in self
            .added
            .iter()
            .chain(self.body_changed.iter())
            .chain(self.interface_changed.iter())
            .chain(self.invalidated_by_dependency.iter())
        {
            if seen.insert(id.clone()) {
                out.push(id.clone());
            }
        }
        out
    }
}

/// Implementación principal del SMG con soporte opcional de persistencia en `redb`.
///
/// La invalidación es intencionalmente de **un solo nivel**: dado que `H(v)` depende únicamente
/// de `H_interface(u)` de sus dependencias directas, si cambia la interfaz de `u` se invalida
/// su llamador directo `v`, pero no el llamador de `v` (verificación modular por contrato).
pub struct SemanticGraph {
    module: HirModule,
    deps: SemanticDeps,
    records: BTreeMap<NodeId, NodeRecord>,
    verified: BTreeMap<NodeId, NodeHash>,
    sources: BTreeMap<String, String>,
    store: Option<RedbStore>,
}

impl Default for SemanticGraph {
    fn default() -> Self {
        Self::in_memory()
    }
}

impl SemanticGraph {
    /// Crea un SMG en memoria sin respaldo en disco.
    pub fn in_memory() -> Self {
        Self {
            module: HirModule::default(),
            deps: SemanticDeps::default(),
            records: BTreeMap::new(),
            verified: BTreeMap::new(),
            sources: BTreeMap::new(),
            store: None,
        }
    }

    /// Abre o crea un SMG persistente en `path` mediante `redb` y carga el estado previo.
    pub fn open(path: &Path) -> Result<Self, SmgError> {
        let store = RedbStore::open(path)?;
        let (records, verified) = store.load()?;
        Ok(Self {
            module: HirModule::default(),
            deps: SemanticDeps::default(),
            records,
            verified,
            sources: BTreeMap::new(),
            store: Some(store),
        })
    }

    /// Registra el texto fuente original asociado a `file` para extraer slices legibles.
    pub fn register_source(&mut self, file: impl Into<String>, source: impl Into<String>) {
        self.sources.insert(file.into(), source.into());
    }

    /// Persiste los hashes y nodos verificados en disco (no-op en modo memoria).
    pub fn save(&self) -> Result<(), SmgError> {
        if let Some(store) = &self.store {
            store.save(&self.records, &self.verified)?;
        }
        Ok(())
    }

    pub fn record(&self, id: &NodeId) -> Option<&NodeRecord> {
        self.records.get(id)
    }

    pub fn current_hash(&self, id: &NodeId) -> Option<NodeHash> {
        self.records.get(id).map(|r| r.full)
    }

    pub fn semantic_deps(&self) -> &SemanticDeps {
        &self.deps
    }

    /// Compara `hir` contra los hashes almacenados y clasifica el impacto de cada cambio.
    ///
    /// La propiedad de aislamiento garantiza que si cambia el cuerpo de `u` sin alterar su
    /// firma ni sus contratos, `H_interface(u)` permanece constante y sus llamadores no se
    /// invalidan ni entran en `changed()`.
    pub fn compute_diff_report(&mut self, hir: &HirModule) -> DiffReport {
        let deps = build_semantic_deps(hir);
        let mut new_records = BTreeMap::new();
        let mut report = DiffReport::default();

        for id in &hir.order {
            let Some(node) = hir.get(id) else {
                continue;
            };
            let node_deps = deps.deps_of(id);
            let rec = NodeRecord {
                full: node_hash(hir, &node_deps, node),
                interface: interface_hash(node),
                local: local_hash(node),
            };

            match self.records.get(id) {
                None => report.added.push(id.clone()),
                Some(old) if old.interface != rec.interface => {
                    report.interface_changed.push(id.clone());
                }
                Some(old) if old.local != rec.local => {
                    report.body_changed.push(id.clone());
                }
                Some(old) if old.full != rec.full => {
                    report.invalidated_by_dependency.push(id.clone());
                }
                Some(_) => {}
            }

            new_records.insert(id.clone(), rec);
        }

        for old_id in self.records.keys() {
            if !new_records.contains_key(old_id) {
                report.removed.push(old_id.clone());
                self.verified.remove(old_id);
            }
        }

        self.records = new_records;
        self.module = hir.clone();
        self.deps = deps;
        report
    }
}

impl SemanticMemoryGraph for SemanticGraph {
    fn compute_diff(&mut self, hir: &HirModule) -> Vec<NodeId> {
        self.compute_diff_report(hir).changed()
    }

    fn is_verified_cached(&self, node_id: &NodeId, hash: &NodeHash) -> bool {
        self.verified.get(node_id) == Some(hash)
    }

    fn mark_verified(&mut self, node_id: NodeId, hash: NodeHash) {
        self.verified.insert(node_id, hash);
    }

    fn export_slice(&self, node_id: &NodeId) -> Result<ContextSlice, SmgError> {
        let node = self
            .module
            .get(node_id)
            .ok_or_else(|| SmgError::NodeNotFound(node_id.clone()))?;

        let target_source = extract_full_source(node, &self.sources);

        // Vecinos = Dep(v) ∪ Callers(v), ordenados y sin duplicados ni auto-referencia.
        let mut seen = BTreeSet::new();
        seen.insert(node_id.clone());
        let mut dependency_contracts = Vec::new();

        for neighbor_id in self
            .deps
            .deps_of(node_id)
            .into_iter()
            .chain(self.deps.users_of(node_id))
        {
            if !seen.insert(neighbor_id.clone()) {
                continue;
            }
            if let Some(neighbor) = self.module.get(&neighbor_id) {
                dependency_contracts.push(extract_interface_stub(
                    &self.module,
                    neighbor,
                    &self.sources,
                ));
            }
        }

        Ok(ContextSlice::build(
            node_id.as_str().to_string(),
            target_source,
            dependency_contracts,
        ))
    }
}
