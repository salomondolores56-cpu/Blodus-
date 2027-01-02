//! Intérprete concreto del HIR para calcular `result` en contraejemplos (Sección 4.3).

use std::collections::BTreeMap;

use blodus_ast::{BinaryOp, UnaryOp};
use blodus_hir::{
    resolve_callee, HirBlock, HirExpr, HirExprKind, HirFunction, HirModule, HirNodeKind,
    HirStmtKind,
};

use crate::encode::EnumTable;
use crate::rational::Rational;
use crate::term::{eval_arith, eval_cmp, ArithOp, CmpOp, Model, Value};

const MAX_CALL_DEPTH: usize = 32;
const MAX_LOOP_ITERS: usize = 256;

enum Flow {
    Next,
    Return(Option<Value>),
}

/// Ejecuta concretamente el cuerpo de `func` sobre los valores de entrada de `model`.
/// Devuelve `None` si falta algún valor, hay división por cero, overflow o construcción no soportada.
pub fn eval_function(
    module: &HirModule,
    caller_mod: Option<&str>,
    func: &HirFunction,
    model: &Model,
    enums: &EnumTable,
) -> Option<Value> {
    let mut env = BTreeMap::new();
    for (k, v) in model {
        if !k.contains('#') && k != "result" {
            env.insert(k.clone(), *v);
        }
    }
    match exec_block(module, caller_mod, &func.body, &mut env, enums, 0)? {
        Flow::Return(val) => val,
        Flow::Next => None,
    }
}

fn exec_block(
    module: &HirModule,
    caller_mod: Option<&str>,
    block: &HirBlock,
    env: &mut BTreeMap<String, Value>,
    enums: &EnumTable,
    depth: usize,
) -> Option<Flow> {
    for stmt in &block.stmts {
        match &stmt.kind {
            HirStmtKind::Let { name, value, .. } => {
                let val = eval_expr(module, caller_mod, value, env, enums, depth)?;
                env.insert(name.clone(), val);
            }
            HirStmtKind::Assign { target, value } => {
                let key = match &target.kind {
                    HirExprKind::Ident(n) => n.clone(),
                    HirExprKind::FieldAccess { object, field } => {
                        if let HirExprKind::Ident(base) = &object.kind {
                            format!("{base}.{field}")
                        } else {
                            return None;
                        }
                    }
                    _ => return None,
                };
                let val = eval_expr(module, caller_mod, value, env, enums, depth)?;
                env.insert(key, val);
            }
            HirStmtKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                let cond = match eval_expr(module, caller_mod, condition, env, enums, depth)? {
                    Value::Bool(b) => b,
                    _ => return None,
                };
                let flow = if cond {
                    exec_block(module, caller_mod, then_branch, env, enums, depth)?
                } else if let Some(els) = else_branch {
                    exec_block(module, caller_mod, els, env, enums, depth)?
                } else {
                    Flow::Next
                };
                if matches!(flow, Flow::Return(_)) {
                    return Some(flow);
                }
            }
            HirStmtKind::Return(Some(expr)) => {
                let val = eval_expr(module, caller_mod, expr, env, enums, depth)?;
                return Some(Flow::Return(Some(val)));
            }
            HirStmtKind::Return(None) => return Some(Flow::Return(None)),
            HirStmtKind::Expr(expr) => {
                let _ = eval_expr(module, caller_mod, expr, env, enums, depth)?;
            }
            HirStmtKind::While {
                condition, body, ..
            } => {
                let mut iters = 0usize;
                loop {
                    let Value::Bool(cond) =
                        eval_expr(module, caller_mod, condition, env, enums, depth)?
                    else {
                        return None;
                    };
                    if !cond {
                        break;
                    }
                    iters += 1;
                    if iters > MAX_LOOP_ITERS {
                        return None;
                    }
                    let flow = exec_block(module, caller_mod, body, env, enums, depth)?;
                    if matches!(flow, Flow::Return(_)) {
                        return Some(flow);
                    }
                }
            }
            HirStmtKind::For {
                binding,
                start,
                end,
                body,
                ..
            } => {
                let Value::Int(s) = eval_expr(module, caller_mod, start, env, enums, depth)? else {
                    return None;
                };
                let Value::Int(e) = eval_expr(module, caller_mod, end, env, enums, depth)? else {
                    return None;
                };
                if e > s && (e - s) > MAX_LOOP_ITERS as i128 {
                    return None;
                }
                let prev = env.get(binding).copied();
                let mut cur = s;
                while cur < e {
                    env.insert(binding.clone(), Value::Int(cur));
                    let flow = exec_block(module, caller_mod, body, env, enums, depth)?;
                    if matches!(flow, Flow::Return(_)) {
                        return Some(flow);
                    }
                    cur = cur.checked_add(1)?;
                }
                if let Some(p) = prev {
                    env.insert(binding.clone(), p);
                } else {
                    env.remove(binding);
                }
            }
            HirStmtKind::ParallelFor { .. } | HirStmtKind::Arena { .. } => return None,
        }
    }
    Some(Flow::Next)
}

fn eval_expr(
    module: &HirModule,
    caller_mod: Option<&str>,
    expr: &HirExpr,
    env: &BTreeMap<String, Value>,
    enums: &EnumTable,
    depth: usize,
) -> Option<Value> {
    match &expr.kind {
        HirExprKind::IntLit(v) => Some(Value::Int(*v as i128)),
        HirExprKind::FloatLit(v) => Some(Value::Real(Rational::from_f64_literal(*v)?)),
        HirExprKind::BoolLit(b) => Some(Value::Bool(*b)),
        HirExprKind::StringLit(_)
        | HirExprKind::ArrayLit(_)
        | HirExprKind::Range { .. }
        | HirExprKind::Quantifier { .. }
        | HirExprKind::StructLit { .. }
        | HirExprKind::Match { .. }
        | HirExprKind::Try { .. } => None,
        HirExprKind::Index { object, index } => {
            let HirExprKind::Ident(arr_name) = &object.kind else {
                return None;
            };
            let Value::Int(idx) = eval_expr(module, caller_mod, index, env, enums, depth)? else {
                return None;
            };
            if let Some(v) = env.get(&format!("{arr_name}@{idx}")) {
                return Some(*v);
            }
            if let Some(Value::Int(len)) = env.get(&format!("{arr_name}.len")) {
                if idx >= 0 && idx < *len {
                    return Some(Value::Int(0));
                }
            }
            None
        }
        HirExprKind::Ident(name) => env.get(name).copied(),
        HirExprKind::FieldAccess { object, field } => {
            if let HirExprKind::Ident(base) = &object.kind {
                env.get(&format!("{base}.{field}")).copied()
            } else {
                None
            }
        }
        HirExprKind::Path(segs) => {
            let key = segs.join("::");
            Some(Value::Int(enums.lookup_id(&key)?))
        }
        HirExprKind::Unary { op, expr: inner } => {
            let v = eval_expr(module, caller_mod, inner, env, enums, depth)?;
            match (op, v) {
                (UnaryOp::Not, Value::Bool(b)) => Some(Value::Bool(!b)),
                (UnaryOp::Neg, Value::Int(i)) => Some(Value::Int(i.checked_neg()?)),
                (UnaryOp::Neg, Value::Real(r)) => Some(Value::Real(r.checked_neg()?)),
                _ => None,
            }
        }
        HirExprKind::Binary { left, op, right } => {
            let lv = eval_expr(module, caller_mod, left, env, enums, depth)?;
            let rv = eval_expr(module, caller_mod, right, env, enums, depth)?;
            match op {
                BinaryOp::Implies => match (lv, rv) {
                    (Value::Bool(a), Value::Bool(b)) => Some(Value::Bool(!a || b)),
                    _ => None,
                },
                BinaryOp::Or => match (lv, rv) {
                    (Value::Bool(a), Value::Bool(b)) => Some(Value::Bool(a || b)),
                    _ => None,
                },
                BinaryOp::And => match (lv, rv) {
                    (Value::Bool(a), Value::Bool(b)) => Some(Value::Bool(a && b)),
                    _ => None,
                },
                BinaryOp::Eq => eval_cmp(CmpOp::Eq, lv, rv),
                BinaryOp::Ne => eval_cmp(CmpOp::Ne, lv, rv),
                BinaryOp::Lt => eval_cmp(CmpOp::Lt, lv, rv),
                BinaryOp::Le => eval_cmp(CmpOp::Le, lv, rv),
                BinaryOp::Gt => eval_cmp(CmpOp::Gt, lv, rv),
                BinaryOp::Ge => eval_cmp(CmpOp::Ge, lv, rv),
                BinaryOp::Add => eval_arith(ArithOp::Add, lv, rv),
                BinaryOp::Sub => eval_arith(ArithOp::Sub, lv, rv),
                BinaryOp::Mul => eval_arith(ArithOp::Mul, lv, rv),
                BinaryOp::Div => eval_arith(ArithOp::Div, lv, rv),
                BinaryOp::Mod => eval_arith(ArithOp::Mod, lv, rv),
            }
        }
        HirExprKind::Call { callee, args } => {
            if let Some(target_id) = resolve_callee(module, caller_mod, callee) {
                if depth >= MAX_CALL_DEPTH {
                    return None;
                }
                let target_node = module.get(&target_id)?;
                let HirNodeKind::Function(callee_fn) = &target_node.kind else {
                    return None;
                };
                if args.len() != callee_fn.params.len() {
                    return None;
                }

                let mut callee_env = BTreeMap::new();
                for (param, arg) in callee_fn.params.iter().zip(args.iter()) {
                    if let HirExprKind::Ident(arg_name) = &arg.kind {
                        let prefix = format!("{arg_name}.");
                        let mut copied_fields = false;
                        for (k, v) in env {
                            if let Some(rest) = k.strip_prefix(&prefix) {
                                callee_env.insert(format!("{}.{rest}", param.name), *v);
                                copied_fields = true;
                            }
                        }
                        let len_key = format!("{arg_name}.len");
                        if let Some(&len_val) = env.get(&len_key) {
                            callee_env.insert(format!("{}.len", param.name), len_val);
                            let arr_prefix = format!("{arg_name}@");
                            for (k, v) in env {
                                if let Some(rest) = k.strip_prefix(&arr_prefix) {
                                    callee_env.insert(format!("{}@{rest}", param.name), *v);
                                }
                            }
                            continue;
                        }
                        if copied_fields {
                            continue;
                        }
                    }
                    let val = eval_expr(module, caller_mod, arg, env, enums, depth)?;
                    callee_env.insert(param.name.clone(), val);
                }

                return match exec_block(
                    module,
                    target_node.hot_module.as_deref(),
                    &callee_fn.body,
                    &mut callee_env,
                    enums,
                    depth + 1,
                )? {
                    Flow::Return(val) => val,
                    Flow::Next => None,
                };
            }

            if let HirExprKind::Ident(name) = &callee.kind {
                if name == "len" && args.len() == 1 {
                    if let HirExprKind::Ident(arr_name) = &args[0].kind {
                        return env.get(&format!("{arr_name}.len")).copied();
                    }
                    return None;
                }
                if (name == "max" || name == "min") && args.len() == 2 {
                    let a = eval_expr(module, caller_mod, &args[0], env, enums, depth)?;
                    let b = eval_expr(module, caller_mod, &args[1], env, enums, depth)?;
                    let op = if name == "max" { CmpOp::Ge } else { CmpOp::Le };
                    return match eval_cmp(op, a, b)? {
                        Value::Bool(true) => Some(a),
                        Value::Bool(false) => Some(b),
                        _ => None,
                    };
                }
                if name == "abs" && args.len() == 1 {
                    let a = eval_expr(module, caller_mod, &args[0], env, enums, depth)?;
                    return match a {
                        Value::Int(i) => Some(Value::Int(i.checked_abs()?)),
                        Value::Real(r) => {
                            if r.is_negative() {
                                Some(Value::Real(r.checked_neg()?))
                            } else {
                                Some(Value::Real(r))
                            }
                        }
                        Value::Bool(_) => None,
                    };
                }
            }
            None
        }
    }
}
