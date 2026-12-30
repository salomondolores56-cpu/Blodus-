//! Motor de verificación formal Rattle (Cálculo WP + SMT-LIB2 / solver exacto) integrado con `blodus-smg`.

pub mod encode;
pub mod interp;
pub mod rational;
pub mod solver;
pub mod term;
pub mod wp;

#[cfg(test)]
mod tests;

use std::collections::BTreeMap;

use blodus_ast::{
    ContractKind, CounterexampleValue, Diagnostic, DiagnosticPhase, DiagnosticStatus, Span,
};
use blodus_hir::{HirFunction, HirModule, HirNode, HirNodeKind, NodeId};
use blodus_smg::{NodeHash, SemanticGraph, SemanticMemoryGraph};

use encode::{
    bind_param, collect_local_sorts, encode_expr, encode_return_contract, resolve_type, EncodeCtx,
    EnumTable, ResolvedType,
};
use interp::eval_function;
use solver::{auto_backend, SatResult, SmtBackend, SmtQuery};
use term::{Model, Sort, Term, Value};
use wp::{CallMode, WpCtx};

/// Identificador canónico de este crate dentro del workspace.
pub const CRATE_NAME: &str = "blodus-verifier";

/// Versión del motor WP; cambiarla invalida automáticamente pruebas cacheadas en `redb`.
pub const VERIFIER_VERSION: &str = "rattle-wp-1";

/// Calcula la clave de caché en `blodus-smg` combinando `VERIFIER_VERSION` y el hash del nodo.
///
/// `H(v)` cubre cuerpo, firma, contratos y `H_interface` de `Dep(v)` (contratos de funciones
/// llamadas y tipos referenciados). Es exactamente la información de la que depende una prueba
/// modular WP, por lo que reutilizar el resultado cuando la clave coincide es sólido.
pub fn cache_key(node_hash: &NodeHash) -> NodeHash {
    let mut hasher = blake3::Hasher::new_derive_key("blodus verifier cache v1");
    hasher.update(&(VERIFIER_VERSION.len() as u64).to_le_bytes());
    hasher.update(VERIFIER_VERSION.as_bytes());
    hasher.update(node_hash.as_bytes());
    NodeHash::from_bytes(*hasher.finalize().as_bytes())
}

/// Estado final de verificación de un nodo.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NodeStatus {
    Verified,
    Cached,
    Failed,
    Unsupported,
    Skipped,
}

/// Resultado de verificación de un nodo individual.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NodeReport {
    pub node_id: NodeId,
    pub status: NodeStatus,
    pub obligations: usize,
}

/// Informe completo de verificación de un módulo HIR.
#[derive(Clone, Debug, PartialEq)]
pub struct VerifyReport {
    pub nodes: Vec<NodeReport>,
    pub diagnostics: Vec<Diagnostic>,
    pub backend: &'static str,
}

impl VerifyReport {
    /// Devuelve `true` si no se emitió ningún diagnóstico de severidad `Error`.
    pub fn is_ok(&self) -> bool {
        !self
            .diagnostics
            .iter()
            .any(|d| d.status == DiagnosticStatus::Error)
    }

    pub fn count(&self, status: NodeStatus) -> usize {
        self.nodes.iter().filter(|n| n.status == status).count()
    }
}

/// Verificador formal Rattle respaldado por un `SmtBackend` intercambiable.
pub struct Verifier {
    backend: Box<dyn SmtBackend>,
}

impl Verifier {
    pub fn new(backend: Box<dyn SmtBackend>) -> Self {
        Self { backend }
    }

    /// Selecciona automáticamente el driver Z3 (si existe) o el solver exacto integrado.
    pub fn with_auto_backend() -> Self {
        Self::new(auto_backend())
    }

    pub fn backend_name(&self) -> &'static str {
        self.backend.name()
    }

    /// Verifica formalmente una función o sistema individual dentro de `module`.
    pub fn verify_function(
        &self,
        module: &HirModule,
        id: &NodeId,
    ) -> (NodeStatus, usize, Vec<Diagnostic>) {
        let Some(node) = module.get(id) else {
            return (NodeStatus::Skipped, 0, Vec::new());
        };

        match &node.kind {
            HirNodeKind::Function(func) => self.verify_fn_node(module, node, func),
            HirNodeKind::System(sys) => {
                if sys.contracts.is_empty() {
                    return (NodeStatus::Skipped, 0, Vec::new());
                }
                let diag = Diagnostic::warning(
                    DiagnosticPhase::Verifier,
                    "W4003",
                    node.span.clone(),
                    "Verificación formal de sistemas ECS aún no soportada (cuantificadores/'parallel for')",
                )
                .with_node_id(node.id.as_str());
                (NodeStatus::Unsupported, 0, vec![diag])
            }
            HirNodeKind::Type(_) | HirNodeKind::Component(_) => {
                (NodeStatus::Skipped, 0, Vec::new())
            }
        }
    }

    /// Verifica todos los nodos ejecutables de `module`, aprovechando la caché de `blodus-smg`.
    pub fn verify_module(&self, module: &HirModule, smg: &mut SemanticGraph) -> VerifyReport {
        let _ = smg.compute_diff(module);

        let mut nodes = Vec::new();
        let mut diagnostics = Vec::new();

        for id in &module.order {
            let Some(node) = module.get(id) else {
                continue;
            };
            if !matches!(node.kind, HirNodeKind::Function(_) | HirNodeKind::System(_)) {
                continue;
            }

            let Some(node_hash) = smg.current_hash(id) else {
                continue;
            };
            let key = cache_key(&node_hash);

            if smg.is_verified_cached(id, &key) {
                nodes.push(NodeReport {
                    node_id: id.clone(),
                    status: NodeStatus::Cached,
                    obligations: 0,
                });
                continue;
            }

            let (status, obligations, diags) = self.verify_function(module, id);
            if status == NodeStatus::Verified {
                smg.mark_verified(id.clone(), key);
            }
            nodes.push(NodeReport {
                node_id: id.clone(),
                status,
                obligations,
            });
            diagnostics.extend(diags);
        }

        VerifyReport {
            nodes,
            diagnostics,
            backend: self.backend.name(),
        }
    }

    fn verify_fn_node(
        &self,
        module: &HirModule,
        node: &HirNode,
        func: &HirFunction,
    ) -> (NodeStatus, usize, Vec<Diagnostic>) {
        let mut enums = EnumTable::default();
        let mut sorts = BTreeMap::new();
        let mut warnings = Vec::new();

        // Avisos W4004 para cláusulas aún no verificadas.
        for c in &func.contracts {
            match c.kind {
                ContractKind::Invariant => warnings.push(
                    Diagnostic::warning(
                        DiagnosticPhase::Verifier,
                        "W4004",
                        c.span.clone(),
                        "Cláusula 'invariant' aún no verificada",
                    )
                    .with_node_id(node.id.as_str()),
                ),
                ContractKind::Decreases => warnings.push(
                    Diagnostic::warning(
                        DiagnosticPhase::Verifier,
                        "W4004",
                        c.span.clone(),
                        "Cláusula 'decreases' aún no verificada",
                    )
                    .with_node_id(node.id.as_str()),
                ),
                ContractKind::Requires | ContractKind::Ensures => {}
            }
        }

        let mut ectx = EncodeCtx::new(module, node.hot_module.as_deref(), &mut enums, &mut sorts);

        let prepared = (|| -> Result<_, encode::EncodeError> {
            let mut pre_parts = Vec::new();
            for param in &func.params {
                pre_parts.push(bind_param(&param.name, &param.ty, &mut ectx)?);
            }

            for c in &func.contracts {
                if matches!(c.kind, ContractKind::Requires) {
                    let (t, _) = encode_expr(&c.expr, &mut ectx, false)?;
                    pre_parts.push(t);
                }
            }

            let (ret_type_name, ret_contract) = encode_return_contract(func, &mut ectx)?;
            let is_unit = func.return_type.is_none();

            let mut ensures_list = Vec::new();
            ectx.allow_result = true;
            for c in &func.contracts {
                if matches!(c.kind, ContractKind::Ensures) {
                    let (t, _) = encode_expr(&c.expr, &mut ectx, false)?;
                    ensures_list.push((t, c.span.clone()));
                }
            }
            ectx.allow_result = false;

            collect_local_sorts(&func.body, &mut ectx)?;

            // Construir todas las obligaciones WP para poblar `EnumTable` y `discovered_calls`.
            let mut obligations: Vec<Obligation> = Vec::new();

            // 1. E4001: Postcondiciones `ensures`
            let mut first_calls = None;
            for (ens_term, ens_span) in ensures_list {
                let q_end = if is_unit {
                    ens_term.clone()
                } else {
                    Term::Bool(true)
                };
                ectx.call_counter = 0;
                let mut wp = WpCtx::new(ens_term, CallMode::AssumeAll);
                let w = wp.wp_block(&func.body, q_end, &mut ectx)?;
                if first_calls.is_none() {
                    first_calls = Some(wp.discovered_calls);
                }
                obligations.push(Obligation {
                    code: "E4001",
                    message: "Postcondición 'ensures' no demostrada".to_string(),
                    clause_label: "ensures",
                    w,
                    span: ens_span,
                });
            }

            // 2. E4005: Cotas y refinamiento del tipo de retorno
            if let Some(rname) = ret_type_name {
                if !matches!(ret_contract, Term::Bool(true)) {
                    ectx.call_counter = 0;
                    let mut wp = WpCtx::new(ret_contract, CallMode::AssumeAll);
                    let w = wp.wp_block(&func.body, Term::Bool(true), &mut ectx)?;
                    if first_calls.is_none() {
                        first_calls = Some(wp.discovered_calls);
                    }
                    obligations.push(Obligation {
                        code: "E4005",
                        message: format!(
                            "Valor de retorno fuera del rango o refinamiento de '{rname}'"
                        ),
                        clause_label: "tipo de retorno",
                        w,
                        span: node.span.clone(),
                    });
                }
            }

            // 3. E4008: Funciones no-unit deben retornar en todos los caminos
            if !is_unit {
                ectx.call_counter = 0;
                let mut wp = WpCtx::new(Term::Bool(true), CallMode::AssumeAll);
                let w = wp.wp_block(&func.body, Term::Bool(false), &mut ectx)?;
                if first_calls.is_none() {
                    first_calls = Some(wp.discovered_calls);
                }
                obligations.push(Obligation {
                    code: "E4008",
                    message: "La función puede terminar sin 'return'".to_string(),
                    clause_label: "return",
                    w,
                    span: node.span.clone(),
                });
            }

            // 4. E4006: Precondición `requires` de cada llamada encontrada
            let discovered = first_calls.unwrap_or_else(|| {
                ectx.call_counter = 0;
                let mut wp = WpCtx::new(Term::Bool(true), CallMode::AssumeAll);
                let _ = wp.wp_block(&func.body, Term::Bool(true), &mut ectx);
                wp.discovered_calls
            });
            for call in discovered {
                ectx.call_counter = 0;
                let mut wp = WpCtx::new(Term::Bool(true), CallMode::AssertOnly(call.index));
                let w = wp.wp_block(&func.body, Term::Bool(true), &mut ectx)?;
                obligations.push(Obligation {
                    code: "E4006",
                    message: format!(
                        "Precondición 'requires' de '{}' no demostrada en la llamada",
                        call.callee
                    ),
                    clause_label: "requires en llamada",
                    w,
                    span: call.span,
                });
            }

            // Añadir dominio de parámetros con sort `Enum(...)`.
            for param in &func.params {
                if let Some(ResolvedType::Scalar {
                    sort: Sort::Enum(ty_name),
                    ..
                }) = ectx.param_types.get(&param.name)
                {
                    let ids = ectx.enums.ids_for_type(ty_name);
                    if !ids.is_empty() {
                        let v = Term::Var(param.name.clone());
                        let dom = Term::or_all(
                            ids.into_iter()
                                .map(|id| Term::cmp(term::CmpOp::Eq, v.clone(), Term::Int(id))),
                        );
                        pre_parts.push(dom);
                    }
                }
            }

            Ok((Term::and_all(pre_parts), obligations))
        })();

        let (precondition, obligations) = match prepared {
            Ok(data) => data,
            Err(err) => {
                let diag = Diagnostic::warning(
                    DiagnosticPhase::Verifier,
                    "W4003",
                    node.span.clone(),
                    format!("No soportado por el verificador: {}", err.message),
                )
                .with_node_id(node.id.as_str());
                return (NodeStatus::Unsupported, 0, vec![diag]);
            }
        };

        let mut diags = warnings;
        let mut failed = false;

        // W4007: detectar contrato vacuo si P es insatisfacible.
        if !matches!(precondition, Term::Bool(true)) {
            let p_query = SmtQuery::new(sorts.clone(), precondition.clone());
            if matches!(self.backend.check(&p_query), SatResult::Unsat) {
                diags.push(
                    Diagnostic::warning(
                        DiagnosticPhase::Verifier,
                        "W4007",
                        node.span.clone(),
                        "contrato vacuo: precondiciones insatisfacibles",
                    )
                    .with_node_id(node.id.as_str()),
                );
            }
        }

        let obligation_count = obligations.len();
        let ret_enum_name = func.return_type.as_ref().and_then(|rt| {
            match resolve_type(module, node.hot_module.as_deref(), &rt.name, 0).ok()? {
                ResolvedType::Scalar {
                    sort: Sort::Enum(name),
                    ..
                } => Some(name),
                _ => None,
            }
        });

        for ob in obligations {
            // CheckSMT(P ∧ ¬W) == UNSAT  <=>  VC válida
            let neg_vc = Term::and(precondition.clone(), !ob.w);
            let query = SmtQuery::new(sorts.clone(), neg_vc);
            match self.backend.check(&query) {
                SatResult::Unsat => {}
                SatResult::Sat(model) => {
                    failed = true;
                    let ce = build_counterexample(
                        module,
                        node.hot_module.as_deref(),
                        func,
                        &model,
                        &sorts,
                        &enums,
                        ret_enum_name.as_deref(),
                    );
                    diags.push(
                        Diagnostic::error(DiagnosticPhase::Verifier, ob.code, ob.span, ob.message)
                            .with_node_id(node.id.as_str())
                            .with_counterexample(ce),
                    );
                }
                SatResult::Unknown(reason) => {
                    failed = true;
                    diags.push(
                        Diagnostic::error(
                            DiagnosticPhase::Verifier,
                            "E4002",
                            ob.span,
                            format!(
                                "No se pudo demostrar '{}': {} (backend: {})",
                                ob.clause_label,
                                reason,
                                self.backend.name()
                            ),
                        )
                        .with_node_id(node.id.as_str()),
                    );
                }
            }
        }

        let status = if failed {
            NodeStatus::Failed
        } else {
            NodeStatus::Verified
        };
        (status, obligation_count, diags)
    }
}

struct Obligation {
    code: &'static str,
    message: String,
    clause_label: &'static str,
    w: Term,
    span: Span,
}

fn build_counterexample(
    module: &HirModule,
    caller_mod: Option<&str>,
    func: &HirFunction,
    model: &Model,
    sorts: &BTreeMap<String, Sort>,
    enums: &EnumTable,
    ret_enum_name: Option<&str>,
) -> BTreeMap<String, CounterexampleValue> {
    let mut ce = BTreeMap::new();

    for (name, val) in model {
        if name.contains('#') || name == "result" {
            continue;
        }
        let sort = sorts.get(name).unwrap_or(&Sort::Int);
        ce.insert(name.clone(), value_to_ce(*val, sort, enums));
    }

    if let Some(res_val) = eval_function(module, caller_mod, func, model, enums) {
        let ce_val = if let (Value::Int(id), Some(enum_name)) = (res_val, ret_enum_name) {
            if let Some(path) = enums.name_of(enum_name, id) {
                CounterexampleValue::Str(path.to_string())
            } else {
                value_to_ce(res_val, &Sort::Int, enums)
            }
        } else {
            let ret_sort = sorts.get("result").unwrap_or(&Sort::Int);
            value_to_ce(res_val, ret_sort, enums)
        };
        ce.insert("result".to_string(), ce_val);
    }

    ce
}

fn value_to_ce(val: Value, sort: &Sort, enums: &EnumTable) -> CounterexampleValue {
    match val {
        Value::Int(i) => {
            if let Sort::Enum(ty_name) = sort {
                if let Some(path) = enums.name_of(ty_name, i) {
                    return CounterexampleValue::Str(path.to_string());
                }
            }
            if let Ok(i64_v) = i64::try_from(i) {
                CounterexampleValue::Int(i64_v)
            } else {
                CounterexampleValue::Str(i.to_string())
            }
        }
        Value::Real(r) => CounterexampleValue::Float(r.to_f64()),
        Value::Bool(b) => CounterexampleValue::Bool(b),
    }
}
