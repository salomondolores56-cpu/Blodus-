//! Rebajado (lowering) y desazucarado de AST a HIR, más construcción del grafo de llamadas.

use std::collections::BTreeSet;

use blodus_ast::{
    AssignOp, BinaryOp, Block, Diagnostic, DiagnosticPhase, ElseBranch, Expr, ExprKind, Item,
    MatchArmBody, Program, Stmt, StmtKind,
};

use crate::effects::resolve_callee;
use crate::hir::{
    EffectSet, HirBlock, HirComponent, HirContract, HirEnum, HirExpr, HirExprKind, HirFunction,
    HirMatchArm, HirMatchArmBody, HirModule, HirNode, HirNodeKind, HirStmt, HirStmtKind, HirStruct,
    HirStructLitField, HirSystem, HirType, NodeId,
};

/// Resultado de rebajar un `Program` AST a un `HirModule`.
#[derive(Debug, Clone, PartialEq)]
pub struct LowerResult {
    pub module: HirModule,
    pub diagnostics: Vec<Diagnostic>,
}

impl LowerResult {
    pub fn is_ok(&self) -> bool {
        self.diagnostics.is_empty()
    }
}

/// Transforma un AST de Blodus en un HIR desazucarado con grafo de dependencias (`Dep`/`Callers`).
pub fn lower_program(program: &Program) -> LowerResult {
    let mut module = HirModule::default();
    let mut diagnostics = Vec::new();
    let mut module_stack = Vec::new();

    for item in &program.items {
        lower_item(item, &mut module_stack, &mut module, &mut diagnostics);
    }

    build_call_graph(&mut module);

    LowerResult {
        module,
        diagnostics,
    }
}

fn qualify_id(module_stack: &[String], name: &str) -> (Option<String>, NodeId) {
    if module_stack.is_empty() {
        (None, NodeId::new(name))
    } else {
        let prefix = module_stack.join("::");
        let id = NodeId::new(format!("{prefix}::{name}"));
        (Some(prefix), id)
    }
}

fn insert_node(module: &mut HirModule, node: HirNode, diagnostics: &mut Vec<Diagnostic>) {
    if module.nodes.contains_key(&node.id) {
        diagnostics.push(
            Diagnostic::error(
                DiagnosticPhase::Hir,
                "E3002",
                node.span.clone(),
                format!("Identificador de nodo duplicado '{}'", node.id),
            )
            .with_node_id(node.id.as_str()),
        );
        return;
    }
    module.order.push(node.id.clone());
    module.nodes.insert(node.id.clone(), node);
}

fn lower_item(
    item: &Item,
    module_stack: &mut Vec<String>,
    module: &mut HirModule,
    diagnostics: &mut Vec<Diagnostic>,
) {
    match item {
        Item::HotModule(hm) => {
            module_stack.push(hm.name.clone());
            for inner in &hm.items {
                lower_item(inner, module_stack, module, diagnostics);
            }
            module_stack.pop();
        }
        Item::Type(t) => {
            let (hot_module, id) = qualify_id(module_stack, &t.name);
            let node = HirNode {
                id,
                hot_module,
                kind: HirNodeKind::Type(HirType {
                    name: t.name.clone(),
                    base_type: t.base_type.clone(),
                    refinement: t.refinement.as_ref().map(lower_expr),
                }),
                span: t.span.clone(),
            };
            insert_node(module, node, diagnostics);
        }
        Item::Struct(s) => {
            let (hot_module, id) = qualify_id(module_stack, &s.name);
            let node = HirNode {
                id,
                hot_module,
                kind: HirNodeKind::Struct(HirStruct {
                    name: s.name.clone(),
                    fields: s.fields.clone(),
                }),
                span: s.span.clone(),
            };
            insert_node(module, node, diagnostics);
        }
        Item::Enum(e) => {
            let (hot_module, id) = qualify_id(module_stack, &e.name);
            let node = HirNode {
                id,
                hot_module,
                kind: HirNodeKind::Enum(HirEnum {
                    name: e.name.clone(),
                    variants: e.variants.clone(),
                }),
                span: e.span.clone(),
            };
            insert_node(module, node, diagnostics);
        }
        Item::Component(c) => {
            let (hot_module, id) = qualify_id(module_stack, &c.name);
            let node = HirNode {
                id,
                hot_module,
                kind: HirNodeKind::Component(HirComponent {
                    name: c.name.clone(),
                    fields: c.fields.clone(),
                }),
                span: c.span.clone(),
            };
            insert_node(module, node, diagnostics);
        }
        Item::Fn(f) => {
            let (hot_module, id) = qualify_id(module_stack, &f.name);
            let contracts = f
                .contracts
                .iter()
                .map(|c| HirContract {
                    kind: c.kind,
                    expr: lower_expr(&c.expr),
                    span: c.span.clone(),
                })
                .collect();
            let node = HirNode {
                id,
                hot_module,
                kind: HirNodeKind::Function(HirFunction {
                    name: f.name.clone(),
                    params: f.params.clone(),
                    return_type: f.return_type.clone(),
                    effects: EffectSet::from_ast(&f.effects.effects),
                    contracts,
                    body: lower_block(&f.body),
                }),
                span: f.span.clone(),
            };
            insert_node(module, node, diagnostics);
        }
        Item::System(s) => {
            let (hot_module, id) = qualify_id(module_stack, &s.name);
            let contracts = s
                .contracts
                .iter()
                .map(|c| HirContract {
                    kind: c.kind,
                    expr: lower_expr(&c.expr),
                    span: c.span.clone(),
                })
                .collect();
            let node = HirNode {
                id,
                hot_module,
                kind: HirNodeKind::System(HirSystem {
                    name: s.name.clone(),
                    params: s.params.clone(),
                    query: s.query.clone(),
                    effects: EffectSet::from_ast(&s.effects.effects),
                    contracts,
                    body: lower_block(&s.body),
                }),
                span: s.span.clone(),
            };
            insert_node(module, node, diagnostics);
        }
    }
}

fn lower_block(block: &Block) -> HirBlock {
    HirBlock {
        stmts: block.stmts.iter().map(lower_stmt).collect(),
        span: block.span.clone(),
    }
}

fn lower_stmt(stmt: &Stmt) -> HirStmt {
    let kind = match &stmt.kind {
        StmtKind::Let {
            mutable,
            name,
            ty,
            value,
        } => HirStmtKind::Let {
            mutable: *mutable,
            name: name.clone(),
            ty: ty.clone(),
            value: lower_expr(value),
        },
        StmtKind::Assign { target, op, value } => {
            let hir_target = lower_expr(target);
            let hir_value = lower_expr(value);
            // Desazucarar asignaciones compuestas: `x += e` -> `x = x + e`
            let desugared_value = match op {
                AssignOp::Assign => hir_value,
                AssignOp::AddAssign => make_bin(hir_target.clone(), BinaryOp::Add, hir_value, stmt),
                AssignOp::SubAssign => make_bin(hir_target.clone(), BinaryOp::Sub, hir_value, stmt),
                AssignOp::MulAssign => make_bin(hir_target.clone(), BinaryOp::Mul, hir_value, stmt),
                AssignOp::DivAssign => make_bin(hir_target.clone(), BinaryOp::Div, hir_value, stmt),
            };
            HirStmtKind::Assign {
                target: hir_target,
                value: desugared_value,
            }
        }
        StmtKind::If {
            condition,
            then_branch,
            else_branch,
        } => {
            // Desazucarar `else if` en `else { if ... }`
            let lowered_else = else_branch.as_ref().map(|branch| match branch {
                ElseBranch::Block(b) => lower_block(b),
                ElseBranch::If(nested) => HirBlock {
                    stmts: vec![lower_stmt(nested)],
                    span: nested.span.clone(),
                },
            });
            HirStmtKind::If {
                condition: lower_expr(condition),
                then_branch: lower_block(then_branch),
                else_branch: lowered_else,
            }
        }
        StmtKind::While {
            condition,
            invariants,
            decreases,
            body,
        } => HirStmtKind::While {
            condition: lower_expr(condition),
            invariants: invariants.iter().map(lower_expr).collect(),
            decreases: decreases.as_ref().map(lower_expr),
            body: lower_block(body),
        },
        StmtKind::For {
            binding,
            start,
            end,
            invariants,
            decreases,
            body,
        } => HirStmtKind::For {
            binding: binding.clone(),
            start: lower_expr(start),
            end: lower_expr(end),
            invariants: invariants.iter().map(lower_expr).collect(),
            decreases: decreases.as_ref().map(lower_expr),
            body: lower_block(body),
        },
        StmtKind::ParallelFor {
            binding,
            iterable,
            body,
        } => HirStmtKind::ParallelFor {
            binding: binding.clone(),
            iterable: iterable.clone(),
            body: lower_block(body),
        },
        StmtKind::Arena {
            name,
            capacity,
            body,
        } => HirStmtKind::Arena {
            name: name.clone(),
            capacity: capacity.as_ref().map(lower_expr),
            body: lower_block(body),
        },
        StmtKind::Return(expr) => HirStmtKind::Return(expr.as_ref().map(lower_expr)),
        StmtKind::Expr(expr) => HirStmtKind::Expr(lower_expr(expr)),
    };

    HirStmt {
        kind,
        span: stmt.span.clone(),
    }
}

fn make_bin(left: HirExpr, op: BinaryOp, right: HirExpr, stmt: &Stmt) -> HirExpr {
    HirExpr {
        kind: HirExprKind::Binary {
            left: Box::new(left),
            op,
            right: Box::new(right),
        },
        span: stmt.span.clone(),
    }
}

pub fn lower_expr(expr: &Expr) -> HirExpr {
    let kind = match &expr.kind {
        ExprKind::IntLit(v) => HirExprKind::IntLit(*v),
        ExprKind::FloatLit(v) => HirExprKind::FloatLit(*v),
        ExprKind::BoolLit(v) => HirExprKind::BoolLit(*v),
        ExprKind::StringLit(s) => HirExprKind::StringLit(s.clone()),
        ExprKind::Ident(s) => HirExprKind::Ident(s.clone()),
        ExprKind::Path(segs) => HirExprKind::Path(segs.clone()),
        ExprKind::Unary { op, expr } => HirExprKind::Unary {
            op: *op,
            expr: Box::new(lower_expr(expr)),
        },
        ExprKind::Binary { left, op, right } => HirExprKind::Binary {
            left: Box::new(lower_expr(left)),
            op: *op,
            right: Box::new(lower_expr(right)),
        },
        ExprKind::Call { callee, args } => {
            if args.is_empty() {
                if let ExprKind::FieldAccess { object, field } = &callee.kind {
                    if field == "len" {
                        return HirExpr {
                            kind: HirExprKind::Call {
                                callee: Box::new(HirExpr {
                                    kind: HirExprKind::Ident("len".to_string()),
                                    span: callee.span.clone(),
                                }),
                                args: vec![lower_expr(object)],
                            },
                            span: expr.span.clone(),
                        };
                    }
                }
            }
            HirExprKind::Call {
                callee: Box::new(lower_expr(callee)),
                args: args.iter().map(lower_expr).collect(),
            }
        }
        ExprKind::FieldAccess { object, field } => HirExprKind::FieldAccess {
            object: Box::new(lower_expr(object)),
            field: field.clone(),
        },
        ExprKind::Range { start, end } => HirExprKind::Range {
            start: Box::new(lower_expr(start)),
            end: Box::new(lower_expr(end)),
        },
        ExprKind::ArrayLit(elems) => HirExprKind::ArrayLit(elems.iter().map(lower_expr).collect()),
        ExprKind::Index { object, index } => HirExprKind::Index {
            object: Box::new(lower_expr(object)),
            index: Box::new(lower_expr(index)),
        },
        ExprKind::Quantifier {
            kind,
            binding,
            domain,
            body,
        } => HirExprKind::Quantifier {
            kind: *kind,
            binding: binding.clone(),
            domain: Box::new(lower_expr(domain)),
            body: Box::new(lower_expr(body)),
        },
        ExprKind::StructLit { path, fields } => HirExprKind::StructLit {
            path: path.clone(),
            fields: fields
                .iter()
                .map(|f| HirStructLitField {
                    name: f.name.clone(),
                    value: lower_expr(&f.value),
                    span: f.span.clone(),
                })
                .collect(),
        },
        ExprKind::Match { scrutinee, arms } => HirExprKind::Match {
            scrutinee: Box::new(lower_expr(scrutinee)),
            arms: arms
                .iter()
                .map(|arm| HirMatchArm {
                    pattern: arm.pattern.clone(),
                    body: match &arm.body {
                        MatchArmBody::Expr(e) => HirMatchArmBody::Expr(lower_expr(e)),
                        MatchArmBody::Block(b) => HirMatchArmBody::Block(lower_block(b)),
                    },
                    span: arm.span.clone(),
                })
                .collect(),
        },
        ExprKind::Try { expr } => HirExprKind::Try {
            expr: Box::new(lower_expr(expr)),
        },
    };

    HirExpr {
        kind,
        span: expr.span.clone(),
    }
}

fn build_call_graph(module: &mut HirModule) {
    let mut deps_map = Vec::with_capacity(module.order.len());

    for id in &module.order {
        let Some(node) = module.nodes.get(id) else {
            continue;
        };
        let mut found = BTreeSet::new();
        let caller_mod = node.hot_module.as_deref();

        match &node.kind {
            HirNodeKind::Function(f) => {
                for c in &f.contracts {
                    collect_deps_in_expr(module, caller_mod, &c.expr, &mut found);
                }
                collect_deps_in_block(module, caller_mod, &f.body, &mut found);
            }
            HirNodeKind::System(s) => {
                for c in &s.contracts {
                    collect_deps_in_expr(module, caller_mod, &c.expr, &mut found);
                }
                collect_deps_in_block(module, caller_mod, &s.body, &mut found);
            }
            HirNodeKind::Type(_)
            | HirNodeKind::Struct(_)
            | HirNodeKind::Enum(_)
            | HirNodeKind::Component(_) => {}
        }

        deps_map.push((id.clone(), found));
    }

    for (caller_id, deps) in deps_map {
        for dep_id in &deps {
            module
                .callers
                .entry(dep_id.clone())
                .or_default()
                .insert(caller_id.clone());
        }
        module.dependencies.insert(caller_id, deps);
    }
}

fn collect_deps_in_block(
    module: &HirModule,
    caller_mod: Option<&str>,
    block: &HirBlock,
    out: &mut BTreeSet<NodeId>,
) {
    for stmt in &block.stmts {
        match &stmt.kind {
            HirStmtKind::Let { value, .. } => {
                collect_deps_in_expr(module, caller_mod, value, out);
            }
            HirStmtKind::Assign { target, value } => {
                collect_deps_in_expr(module, caller_mod, target, out);
                collect_deps_in_expr(module, caller_mod, value, out);
            }
            HirStmtKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                collect_deps_in_expr(module, caller_mod, condition, out);
                collect_deps_in_block(module, caller_mod, then_branch, out);
                if let Some(els) = else_branch {
                    collect_deps_in_block(module, caller_mod, els, out);
                }
            }
            HirStmtKind::While {
                condition,
                invariants,
                decreases,
                body,
            } => {
                collect_deps_in_expr(module, caller_mod, condition, out);
                for inv in invariants {
                    collect_deps_in_expr(module, caller_mod, inv, out);
                }
                if let Some(dec) = decreases {
                    collect_deps_in_expr(module, caller_mod, dec, out);
                }
                collect_deps_in_block(module, caller_mod, body, out);
            }
            HirStmtKind::For {
                start,
                end,
                invariants,
                decreases,
                body,
                ..
            } => {
                collect_deps_in_expr(module, caller_mod, start, out);
                collect_deps_in_expr(module, caller_mod, end, out);
                for inv in invariants {
                    collect_deps_in_expr(module, caller_mod, inv, out);
                }
                if let Some(dec) = decreases {
                    collect_deps_in_expr(module, caller_mod, dec, out);
                }
                collect_deps_in_block(module, caller_mod, body, out);
            }
            HirStmtKind::ParallelFor { body, .. } => {
                collect_deps_in_block(module, caller_mod, body, out);
            }
            HirStmtKind::Arena { capacity, body, .. } => {
                if let Some(cap) = capacity {
                    collect_deps_in_expr(module, caller_mod, cap, out);
                }
                collect_deps_in_block(module, caller_mod, body, out);
            }
            HirStmtKind::Return(Some(expr)) | HirStmtKind::Expr(expr) => {
                collect_deps_in_expr(module, caller_mod, expr, out);
            }
            HirStmtKind::Return(None) => {}
        }
    }
}

fn collect_deps_in_expr(
    module: &HirModule,
    caller_mod: Option<&str>,
    expr: &HirExpr,
    out: &mut BTreeSet<NodeId>,
) {
    match &expr.kind {
        HirExprKind::Call { callee, args } => {
            if let Some(target_id) = resolve_callee(module, caller_mod, callee) {
                out.insert(target_id);
            }
            collect_deps_in_expr(module, caller_mod, callee, out);
            for arg in args {
                collect_deps_in_expr(module, caller_mod, arg, out);
            }
        }
        HirExprKind::Unary { expr, .. } => collect_deps_in_expr(module, caller_mod, expr, out),
        HirExprKind::Binary { left, right, .. } => {
            collect_deps_in_expr(module, caller_mod, left, out);
            collect_deps_in_expr(module, caller_mod, right, out);
        }
        HirExprKind::FieldAccess { object, .. } => {
            collect_deps_in_expr(module, caller_mod, object, out);
        }
        HirExprKind::ArrayLit(elems) => {
            for elem in elems {
                collect_deps_in_expr(module, caller_mod, elem, out);
            }
        }
        HirExprKind::Index { object, index } => {
            collect_deps_in_expr(module, caller_mod, object, out);
            collect_deps_in_expr(module, caller_mod, index, out);
        }
        HirExprKind::Range { start, end } => {
            collect_deps_in_expr(module, caller_mod, start, out);
            collect_deps_in_expr(module, caller_mod, end, out);
        }
        HirExprKind::Quantifier { domain, body, .. } => {
            collect_deps_in_expr(module, caller_mod, domain, out);
            collect_deps_in_expr(module, caller_mod, body, out);
        }
        HirExprKind::StructLit { fields, .. } => {
            for field in fields {
                collect_deps_in_expr(module, caller_mod, &field.value, out);
            }
        }
        HirExprKind::Match { scrutinee, arms } => {
            collect_deps_in_expr(module, caller_mod, scrutinee, out);
            for arm in arms {
                match &arm.body {
                    HirMatchArmBody::Expr(e) => {
                        collect_deps_in_expr(module, caller_mod, e, out);
                    }
                    HirMatchArmBody::Block(b) => {
                        collect_deps_in_block(module, caller_mod, b, out);
                    }
                }
            }
        }
        HirExprKind::Try { expr } => {
            collect_deps_in_expr(module, caller_mod, expr, out);
        }
        HirExprKind::IntLit(_)
        | HirExprKind::FloatLit(_)
        | HirExprKind::BoolLit(_)
        | HirExprKind::StringLit(_)
        | HirExprKind::Ident(_)
        | HirExprKind::Path(_) => {}
    }
}
