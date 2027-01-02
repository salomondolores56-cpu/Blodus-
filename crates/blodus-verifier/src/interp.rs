//! Intérprete concreto del HIR para calcular `result` / `result.*` en contraejemplos (Sección 4.3).

use std::collections::BTreeMap;

use blodus_ast::{BinaryOp, PatternBindingKind, PatternKind, TypeExpr, UnaryOp};
use blodus_hir::{
    resolve_callee, HirBlock, HirExpr, HirExprKind, HirFunction, HirMatchArmBody, HirModule,
    HirNodeKind, HirStmtKind,
};

use crate::encode::{join_leaf, resolve_enum_variant_info, EnumTable, ResolvedType};
use crate::rational::Rational;
use crate::term::{eval_arith, eval_cmp, ArithOp, CmpOp, Model, Value};

const MAX_CALL_DEPTH: usize = 32;
const MAX_LOOP_ITERS: usize = 256;

/// Valor concreto producido por el intérprete de contraejemplos.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EvalVal {
    Scalar(Value),
    /// Mapa de sufijos relativos (p.ej. `"x"`, `"header.id"`, `"tag"`, `"ok.x"`, `"v1.0"`).
    Composite(BTreeMap<String, Value>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RetKind {
    Option,
    Result,
}

enum Flow {
    Next,
    Return(Option<EvalVal>),
}

enum ExprOutcome {
    Val(EvalVal),
    Return(Option<EvalVal>),
}

fn ret_kind_of(ty: Option<&TypeExpr>) -> Option<RetKind> {
    match ty?.name.as_str() {
        "Option" => Some(RetKind::Option),
        "Result" => Some(RetKind::Result),
        _ => None,
    }
}

/// Ejecuta concretamente el cuerpo de `func` sobre los valores de entrada de `model`.
/// Devuelve `None` si falta algún valor, hay división por cero, overflow o construcción no soportada.
pub fn eval_function(
    module: &HirModule,
    caller_mod: Option<&str>,
    func: &HirFunction,
    model: &Model,
    enums: &EnumTable,
) -> Option<EvalVal> {
    let mut env = BTreeMap::new();
    for (k, v) in model {
        if !k.contains('#') && k != "result" && !k.starts_with("result.") {
            env.insert(k.clone(), *v);
        }
    }
    let ret_kind = ret_kind_of(func.return_type.as_ref());
    match exec_block(module, caller_mod, &func.body, &mut env, enums, ret_kind, 0)? {
        Flow::Return(val) => val,
        Flow::Next => None,
    }
}

fn write_env_val(env: &mut BTreeMap<String, Value>, prefix: &str, val: &EvalVal) {
    let dot_prefix = format!("{prefix}.");
    env.retain(|k, _| k != prefix && !k.starts_with(&dot_prefix));
    match val {
        EvalVal::Scalar(v) => {
            env.insert(prefix.to_string(), *v);
        }
        EvalVal::Composite(map) => {
            for (suf, v) in map {
                env.insert(join_leaf(prefix, suf), *v);
            }
        }
    }
}

fn read_env_val(env: &BTreeMap<String, Value>, prefix: &str) -> Option<EvalVal> {
    if let Some(v) = env.get(prefix) {
        return Some(EvalVal::Scalar(*v));
    }
    let dot_prefix = format!("{prefix}.");
    let mut sub = BTreeMap::new();
    for (k, v) in env {
        if let Some(rest) = k.strip_prefix(&dot_prefix) {
            sub.insert(rest.to_string(), *v);
        }
    }
    if !sub.is_empty() {
        Some(EvalVal::Composite(sub))
    } else {
        None
    }
}

fn decompose_field_access(expr: &HirExpr) -> Option<(&str, Vec<&str>)> {
    match &expr.kind {
        HirExprKind::Ident(root) => Some((root.as_str(), Vec::new())),
        HirExprKind::FieldAccess { object, field } => {
            let (root, mut fields) = decompose_field_access(object)?;
            fields.push(field.as_str());
            Some((root, fields))
        }
        _ => None,
    }
}

fn exec_block(
    module: &HirModule,
    caller_mod: Option<&str>,
    block: &HirBlock,
    env: &mut BTreeMap<String, Value>,
    enums: &EnumTable,
    ret_kind: Option<RetKind>,
    depth: usize,
) -> Option<Flow> {
    for stmt in &block.stmts {
        match &stmt.kind {
            HirStmtKind::Let { name, value, .. } => {
                let val = match eval_expr(module, caller_mod, value, env, enums, ret_kind, depth)? {
                    ExprOutcome::Val(v) => v,
                    ExprOutcome::Return(r) => return Some(Flow::Return(r)),
                };
                write_env_val(env, name, &val);
            }
            HirStmtKind::Assign { target, value } => {
                let key = match &target.kind {
                    HirExprKind::Ident(n) => n.clone(),
                    HirExprKind::FieldAccess { .. } => {
                        let (root, fields) = decompose_field_access(target)?;
                        format!("{root}.{}", fields.join("."))
                    }
                    _ => return None,
                };
                let val = match eval_expr(module, caller_mod, value, env, enums, ret_kind, depth)? {
                    ExprOutcome::Val(v) => v,
                    ExprOutcome::Return(r) => return Some(Flow::Return(r)),
                };
                write_env_val(env, &key, &val);
            }
            HirStmtKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                let cond_val =
                    match eval_expr(module, caller_mod, condition, env, enums, ret_kind, depth)? {
                        ExprOutcome::Val(v) => v,
                        ExprOutcome::Return(r) => return Some(Flow::Return(r)),
                    };
                let EvalVal::Scalar(Value::Bool(cond)) = cond_val else {
                    return None;
                };
                let flow = if cond {
                    exec_block(module, caller_mod, then_branch, env, enums, ret_kind, depth)?
                } else if let Some(els) = else_branch {
                    exec_block(module, caller_mod, els, env, enums, ret_kind, depth)?
                } else {
                    Flow::Next
                };
                if matches!(flow, Flow::Return(_)) {
                    return Some(flow);
                }
            }
            HirStmtKind::Return(Some(expr)) => {
                let val = match eval_expr(module, caller_mod, expr, env, enums, ret_kind, depth)? {
                    ExprOutcome::Val(v) => v,
                    ExprOutcome::Return(r) => return Some(Flow::Return(r)),
                };
                return Some(Flow::Return(Some(val)));
            }
            HirStmtKind::Return(None) => return Some(Flow::Return(None)),
            HirStmtKind::Expr(expr) => {
                if let ExprOutcome::Return(r) =
                    eval_expr(module, caller_mod, expr, env, enums, ret_kind, depth)?
                {
                    return Some(Flow::Return(r));
                }
            }
            HirStmtKind::While {
                condition, body, ..
            } => {
                let mut iters = 0usize;
                loop {
                    let cond_val = match eval_expr(
                        module, caller_mod, condition, env, enums, ret_kind, depth,
                    )? {
                        ExprOutcome::Val(v) => v,
                        ExprOutcome::Return(r) => return Some(Flow::Return(r)),
                    };
                    let EvalVal::Scalar(Value::Bool(cond)) = cond_val else {
                        return None;
                    };
                    if !cond {
                        break;
                    }
                    iters += 1;
                    if iters > MAX_LOOP_ITERS {
                        return None;
                    }
                    let flow = exec_block(module, caller_mod, body, env, enums, ret_kind, depth)?;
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
                let s_val = match eval_expr(module, caller_mod, start, env, enums, ret_kind, depth)?
                {
                    ExprOutcome::Val(v) => v,
                    ExprOutcome::Return(r) => return Some(Flow::Return(r)),
                };
                let e_val = match eval_expr(module, caller_mod, end, env, enums, ret_kind, depth)? {
                    ExprOutcome::Val(v) => v,
                    ExprOutcome::Return(r) => return Some(Flow::Return(r)),
                };
                let (EvalVal::Scalar(Value::Int(s)), EvalVal::Scalar(Value::Int(e))) =
                    (s_val, e_val)
                else {
                    return None;
                };
                if e > s && (e - s) > MAX_LOOP_ITERS as i128 {
                    return None;
                }
                let prev = env.get(binding).copied();
                let mut cur = s;
                while cur < e {
                    env.insert(binding.clone(), Value::Int(cur));
                    let flow = exec_block(module, caller_mod, body, env, enums, ret_kind, depth)?;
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

fn eval_scalar(
    module: &HirModule,
    caller_mod: Option<&str>,
    expr: &HirExpr,
    env: &mut BTreeMap<String, Value>,
    enums: &EnumTable,
    ret_kind: Option<RetKind>,
    depth: usize,
) -> Option<Result<Value, Option<EvalVal>>> {
    match eval_expr(module, caller_mod, expr, env, enums, ret_kind, depth)? {
        ExprOutcome::Val(EvalVal::Scalar(v)) => Some(Ok(v)),
        ExprOutcome::Val(EvalVal::Composite(_)) => None,
        ExprOutcome::Return(r) => Some(Err(r)),
    }
}

fn eval_expr(
    module: &HirModule,
    caller_mod: Option<&str>,
    expr: &HirExpr,
    env: &mut BTreeMap<String, Value>,
    enums: &EnumTable,
    ret_kind: Option<RetKind>,
    depth: usize,
) -> Option<ExprOutcome> {
    match &expr.kind {
        HirExprKind::IntLit(v) => Some(ExprOutcome::Val(EvalVal::Scalar(Value::Int(*v as i128)))),
        HirExprKind::FloatLit(v) => Some(ExprOutcome::Val(EvalVal::Scalar(Value::Real(
            Rational::from_f64_literal(*v)?,
        )))),
        HirExprKind::BoolLit(b) => Some(ExprOutcome::Val(EvalVal::Scalar(Value::Bool(*b)))),
        HirExprKind::StringLit(_)
        | HirExprKind::ArrayLit(_)
        | HirExprKind::Range { .. }
        | HirExprKind::Quantifier { .. } => None,
        HirExprKind::Index { object, index } => {
            let HirExprKind::Ident(arr_name) = &object.kind else {
                return None;
            };
            let idx = match eval_scalar(module, caller_mod, index, env, enums, ret_kind, depth)? {
                Ok(Value::Int(i)) => i,
                Ok(_) => return None,
                Err(r) => return Some(ExprOutcome::Return(r)),
            };
            if let Some(v) = env.get(&format!("{arr_name}@{idx}")) {
                return Some(ExprOutcome::Val(EvalVal::Scalar(*v)));
            }
            if let Some(Value::Int(len)) = env.get(&format!("{arr_name}.len")) {
                if idx >= 0 && idx < *len {
                    return Some(ExprOutcome::Val(EvalVal::Scalar(Value::Int(0))));
                }
            }
            None
        }
        HirExprKind::Ident(name) => {
            if name == "None" && !env.contains_key("None") {
                let prefix = "None.";
                if !env.keys().any(|k| k.starts_with(prefix)) {
                    let mut map = BTreeMap::new();
                    map.insert("tag".to_string(), Value::Int(0));
                    return Some(ExprOutcome::Val(EvalVal::Composite(map)));
                }
            }
            read_env_val(env, name).map(ExprOutcome::Val)
        }
        HirExprKind::FieldAccess { object, field } => {
            let obj_val = match eval_expr(module, caller_mod, object, env, enums, ret_kind, depth)?
            {
                ExprOutcome::Val(v) => v,
                ExprOutcome::Return(r) => return Some(ExprOutcome::Return(r)),
            };
            let EvalVal::Composite(map) = obj_val else {
                return None;
            };
            if let Some(v) = map.get(field) {
                return Some(ExprOutcome::Val(EvalVal::Scalar(*v)));
            }
            let dot_prefix = format!("{field}.");
            let mut sub = BTreeMap::new();
            for (k, v) in map {
                if let Some(rest) = k.strip_prefix(&dot_prefix) {
                    sub.insert(rest.to_string(), v);
                }
            }
            if !sub.is_empty() {
                Some(ExprOutcome::Val(EvalVal::Composite(sub)))
            } else {
                None
            }
        }
        HirExprKind::StructLit { fields, .. } => {
            let mut out = BTreeMap::new();
            for f in fields {
                let fval =
                    match eval_expr(module, caller_mod, &f.value, env, enums, ret_kind, depth)? {
                        ExprOutcome::Val(v) => v,
                        ExprOutcome::Return(r) => return Some(ExprOutcome::Return(r)),
                    };
                match fval {
                    EvalVal::Scalar(v) => {
                        out.insert(f.name.clone(), v);
                    }
                    EvalVal::Composite(sub) => {
                        for (suf, v) in sub {
                            out.insert(join_leaf(&f.name, &suf), v);
                        }
                    }
                }
            }
            Some(ExprOutcome::Val(EvalVal::Composite(out)))
        }
        HirExprKind::Path(segs) => {
            if segs.len() == 2 && segs[0] == "Option" && segs[1] == "None" {
                let mut map = BTreeMap::new();
                map.insert("tag".to_string(), Value::Int(0));
                return Some(ExprOutcome::Val(EvalVal::Composite(map)));
            }
            if let Ok(Some((ResolvedType::Enum { variants, .. }, vi))) =
                resolve_enum_variant_info(module, caller_mod, segs)
            {
                if !variants[vi].fields.is_empty() {
                    return None;
                }
                let mut map = BTreeMap::new();
                map.insert("tag".to_string(), Value::Int(vi as i128));
                return Some(ExprOutcome::Val(EvalVal::Composite(map)));
            }
            let key = segs.join("::");
            Some(ExprOutcome::Val(EvalVal::Scalar(Value::Int(
                enums.lookup_id(&key)?,
            ))))
        }
        HirExprKind::Unary { op, expr: inner } => {
            let v = match eval_scalar(module, caller_mod, inner, env, enums, ret_kind, depth)? {
                Ok(v) => v,
                Err(r) => return Some(ExprOutcome::Return(r)),
            };
            let out = match (op, v) {
                (UnaryOp::Not, Value::Bool(b)) => Value::Bool(!b),
                (UnaryOp::Neg, Value::Int(i)) => Value::Int(i.checked_neg()?),
                (UnaryOp::Neg, Value::Real(r)) => Value::Real(r.checked_neg()?),
                _ => return None,
            };
            Some(ExprOutcome::Val(EvalVal::Scalar(out)))
        }
        HirExprKind::Binary { left, op, right } => {
            let lv = match eval_scalar(module, caller_mod, left, env, enums, ret_kind, depth)? {
                Ok(v) => v,
                Err(r) => return Some(ExprOutcome::Return(r)),
            };
            match op {
                BinaryOp::And => {
                    let Value::Bool(a) = lv else { return None };
                    if !a {
                        return Some(ExprOutcome::Val(EvalVal::Scalar(Value::Bool(false))));
                    }
                    let rv = match eval_scalar(
                        module, caller_mod, right, env, enums, ret_kind, depth,
                    )? {
                        Ok(v) => v,
                        Err(r) => return Some(ExprOutcome::Return(r)),
                    };
                    let Value::Bool(b) = rv else { return None };
                    return Some(ExprOutcome::Val(EvalVal::Scalar(Value::Bool(b))));
                }
                BinaryOp::Or => {
                    let Value::Bool(a) = lv else { return None };
                    if a {
                        return Some(ExprOutcome::Val(EvalVal::Scalar(Value::Bool(true))));
                    }
                    let rv = match eval_scalar(
                        module, caller_mod, right, env, enums, ret_kind, depth,
                    )? {
                        Ok(v) => v,
                        Err(r) => return Some(ExprOutcome::Return(r)),
                    };
                    let Value::Bool(b) = rv else { return None };
                    return Some(ExprOutcome::Val(EvalVal::Scalar(Value::Bool(b))));
                }
                BinaryOp::Implies => {
                    let Value::Bool(a) = lv else { return None };
                    if !a {
                        return Some(ExprOutcome::Val(EvalVal::Scalar(Value::Bool(true))));
                    }
                    let rv = match eval_scalar(
                        module, caller_mod, right, env, enums, ret_kind, depth,
                    )? {
                        Ok(v) => v,
                        Err(r) => return Some(ExprOutcome::Return(r)),
                    };
                    let Value::Bool(b) = rv else { return None };
                    return Some(ExprOutcome::Val(EvalVal::Scalar(Value::Bool(b))));
                }
                _ => {}
            }
            let rv = match eval_scalar(module, caller_mod, right, env, enums, ret_kind, depth)? {
                Ok(v) => v,
                Err(r) => return Some(ExprOutcome::Return(r)),
            };
            let out = match op {
                BinaryOp::Eq => eval_cmp(CmpOp::Eq, lv, rv)?,
                BinaryOp::Ne => eval_cmp(CmpOp::Ne, lv, rv)?,
                BinaryOp::Lt => eval_cmp(CmpOp::Lt, lv, rv)?,
                BinaryOp::Le => eval_cmp(CmpOp::Le, lv, rv)?,
                BinaryOp::Gt => eval_cmp(CmpOp::Gt, lv, rv)?,
                BinaryOp::Ge => eval_cmp(CmpOp::Ge, lv, rv)?,
                BinaryOp::Add => eval_arith(ArithOp::Add, lv, rv)?,
                BinaryOp::Sub => eval_arith(ArithOp::Sub, lv, rv)?,
                BinaryOp::Mul => eval_arith(ArithOp::Mul, lv, rv)?,
                BinaryOp::Div => eval_arith(ArithOp::Div, lv, rv)?,
                BinaryOp::Mod => eval_arith(ArithOp::Mod, lv, rv)?,
                BinaryOp::And | BinaryOp::Or | BinaryOp::Implies => unreachable!(),
            };
            Some(ExprOutcome::Val(EvalVal::Scalar(out)))
        }
        HirExprKind::Match { scrutinee, arms } => {
            let scrut_val =
                match eval_expr(module, caller_mod, scrutinee, env, enums, ret_kind, depth)? {
                    ExprOutcome::Val(v) => v,
                    ExprOutcome::Return(r) => return Some(ExprOutcome::Return(r)),
                };
            for arm in arms {
                if let Some(bindings) =
                    match_pattern(&scrut_val, &arm.pattern, module, caller_mod, enums)?
                {
                    let mut saved_entries: Vec<(String, BTreeMap<String, Value>)> = Vec::new();
                    for (b_name, b_val) in &bindings {
                        let dot_prefix = format!("{b_name}.");
                        let mut prev_map = BTreeMap::new();
                        for (k, v) in env.iter() {
                            if k == b_name || k.starts_with(&dot_prefix) {
                                prev_map.insert(k.clone(), *v);
                            }
                        }
                        saved_entries.push((b_name.clone(), prev_map));
                        write_env_val(env, b_name, b_val);
                    }

                    let res = match &arm.body {
                        HirMatchArmBody::Expr(e) => {
                            eval_expr(module, caller_mod, e, env, enums, ret_kind, depth)
                        }
                        HirMatchArmBody::Block(b) => {
                            match exec_block(module, caller_mod, b, env, enums, ret_kind, depth) {
                                Some(Flow::Return(r)) => Some(ExprOutcome::Return(r)),
                                Some(Flow::Next) => {
                                    Some(ExprOutcome::Val(EvalVal::Scalar(Value::Bool(false))))
                                }
                                None => None,
                            }
                        }
                    };

                    for (b_name, prev_map) in saved_entries.into_iter().rev() {
                        let dot_prefix = format!("{b_name}.");
                        env.retain(|k, _| k != &b_name && !k.starts_with(&dot_prefix));
                        env.extend(prev_map);
                    }

                    return res;
                }
            }
            None
        }
        HirExprKind::Try { expr: inner } => {
            let inner_val = match eval_expr(module, caller_mod, inner, env, enums, ret_kind, depth)?
            {
                ExprOutcome::Val(v) => v,
                ExprOutcome::Return(r) => return Some(ExprOutcome::Return(r)),
            };
            let EvalVal::Composite(map) = inner_val else {
                return None;
            };
            let Value::Int(tag) = *map.get("tag")? else {
                return None;
            };
            let is_option = match ret_kind {
                Some(RetKind::Option) => true,
                Some(RetKind::Result) => false,
                None => map.keys().any(|k| k == "some" || k.starts_with("some.")),
            };
            if is_option {
                if tag == 0 {
                    let mut out = BTreeMap::new();
                    out.insert("tag".to_string(), Value::Int(0));
                    return Some(ExprOutcome::Return(Some(EvalVal::Composite(out))));
                }
                if tag == 1 {
                    return Some(ExprOutcome::Val(extract_eval_prefix(&map, "some")?));
                }
                None
            } else {
                if tag == 1 {
                    let mut out = BTreeMap::new();
                    out.insert("tag".to_string(), Value::Int(1));
                    for (k, v) in &map {
                        if k == "err" || k.starts_with("err.") {
                            out.insert(k.clone(), *v);
                        }
                    }
                    return Some(ExprOutcome::Return(Some(EvalVal::Composite(out))));
                }
                if tag == 0 {
                    return Some(ExprOutcome::Val(extract_eval_prefix(&map, "ok")?));
                }
                None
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
                        let len_key = format!("{arg_name}.len");
                        if let Some(&len_val) = env.get(&len_key) {
                            callee_env.insert(format!("{}.len", param.name), len_val);
                            let arr_prefix = format!("{arg_name}@");
                            for (k, v) in env.iter() {
                                if let Some(rest) = k.strip_prefix(&arr_prefix) {
                                    callee_env.insert(format!("{}@{rest}", param.name), *v);
                                }
                            }
                            continue;
                        }
                    }
                    let val = match eval_expr(module, caller_mod, arg, env, enums, ret_kind, depth)?
                    {
                        ExprOutcome::Val(v) => v,
                        ExprOutcome::Return(r) => return Some(ExprOutcome::Return(r)),
                    };
                    write_env_val(&mut callee_env, &param.name, &val);
                }

                let callee_ret_kind = ret_kind_of(callee_fn.return_type.as_ref());
                return match exec_block(
                    module,
                    target_node.hot_module.as_deref(),
                    &callee_fn.body,
                    &mut callee_env,
                    enums,
                    callee_ret_kind,
                    depth + 1,
                )? {
                    Flow::Return(Some(val)) => Some(ExprOutcome::Val(val)),
                    Flow::Return(None) => {
                        Some(ExprOutcome::Val(EvalVal::Scalar(Value::Bool(false))))
                    }
                    Flow::Next => None,
                };
            }

            let mut arg_vals = Vec::with_capacity(args.len());
            for arg in args {
                match eval_expr(module, caller_mod, arg, env, enums, ret_kind, depth)? {
                    ExprOutcome::Val(v) => arg_vals.push(v),
                    ExprOutcome::Return(r) => return Some(ExprOutcome::Return(r)),
                }
            }

            if let HirExprKind::Path(segs) = &callee.kind {
                let strs: Vec<&str> = segs.iter().map(String::as_str).collect();
                match strs.as_slice() {
                    ["Option", "Some"] if arg_vals.len() == 1 => {
                        return Some(ExprOutcome::Val(make_option_some(&arg_vals[0])));
                    }
                    ["Result", "Ok"] if arg_vals.len() == 1 => {
                        return Some(ExprOutcome::Val(make_result_ok(&arg_vals[0])));
                    }
                    ["Result", "Err"] if arg_vals.len() == 1 => {
                        return Some(ExprOutcome::Val(make_result_err(&arg_vals[0])));
                    }
                    _ => {
                        if let Ok(Some((ResolvedType::Enum { variants, .. }, vi))) =
                            resolve_enum_variant_info(module, caller_mod, segs)
                        {
                            if arg_vals.len() != variants[vi].fields.len() {
                                return None;
                            }
                            let mut map = BTreeMap::new();
                            map.insert("tag".to_string(), Value::Int(vi as i128));
                            for (fi, aval) in arg_vals.iter().enumerate() {
                                let prefix = format!("v{vi}.{fi}");
                                match aval {
                                    EvalVal::Scalar(v) => {
                                        map.insert(prefix, *v);
                                    }
                                    EvalVal::Composite(sub) => {
                                        for (suf, v) in sub {
                                            map.insert(join_leaf(&prefix, suf), *v);
                                        }
                                    }
                                }
                            }
                            return Some(ExprOutcome::Val(EvalVal::Composite(map)));
                        }
                    }
                }
            }

            if let HirExprKind::Ident(name) = &callee.kind {
                if read_env_val(env, name).is_none() {
                    match name.as_str() {
                        "Some" if arg_vals.len() == 1 => {
                            return Some(ExprOutcome::Val(make_option_some(&arg_vals[0])));
                        }
                        "Ok" if arg_vals.len() == 1 => {
                            return Some(ExprOutcome::Val(make_result_ok(&arg_vals[0])));
                        }
                        "Err" if arg_vals.len() == 1 => {
                            return Some(ExprOutcome::Val(make_result_err(&arg_vals[0])));
                        }
                        _ => {}
                    }
                }
                if name == "len" && args.len() == 1 {
                    if let HirExprKind::Ident(arr_name) = &args[0].kind {
                        return env
                            .get(&format!("{arr_name}.len"))
                            .copied()
                            .map(|v| ExprOutcome::Val(EvalVal::Scalar(v)));
                    }
                    return None;
                }
                if (name == "max" || name == "min") && arg_vals.len() == 2 {
                    let (EvalVal::Scalar(a), EvalVal::Scalar(b)) = (&arg_vals[0], &arg_vals[1])
                    else {
                        return None;
                    };
                    let op = if name == "max" { CmpOp::Ge } else { CmpOp::Le };
                    return match eval_cmp(op, *a, *b)? {
                        Value::Bool(true) => Some(ExprOutcome::Val(EvalVal::Scalar(*a))),
                        Value::Bool(false) => Some(ExprOutcome::Val(EvalVal::Scalar(*b))),
                        _ => None,
                    };
                }
                if name == "abs" && arg_vals.len() == 1 {
                    let EvalVal::Scalar(a) = arg_vals[0] else {
                        return None;
                    };
                    return match a {
                        Value::Int(i) => Some(ExprOutcome::Val(EvalVal::Scalar(Value::Int(
                            i.checked_abs()?,
                        )))),
                        Value::Real(r) => {
                            if r.is_negative() {
                                Some(ExprOutcome::Val(EvalVal::Scalar(Value::Real(
                                    r.checked_neg()?,
                                ))))
                            } else {
                                Some(ExprOutcome::Val(EvalVal::Scalar(Value::Real(r))))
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

fn make_option_some(val: &EvalVal) -> EvalVal {
    let mut map = BTreeMap::new();
    map.insert("tag".to_string(), Value::Int(1));
    match val {
        EvalVal::Scalar(v) => {
            map.insert("some".to_string(), *v);
        }
        EvalVal::Composite(sub) => {
            for (suf, v) in sub {
                map.insert(join_leaf("some", suf), *v);
            }
        }
    }
    EvalVal::Composite(map)
}

fn make_result_ok(val: &EvalVal) -> EvalVal {
    let mut map = BTreeMap::new();
    map.insert("tag".to_string(), Value::Int(0));
    match val {
        EvalVal::Scalar(v) => {
            map.insert("ok".to_string(), *v);
        }
        EvalVal::Composite(sub) => {
            for (suf, v) in sub {
                map.insert(join_leaf("ok", suf), *v);
            }
        }
    }
    EvalVal::Composite(map)
}

fn make_result_err(val: &EvalVal) -> EvalVal {
    let mut map = BTreeMap::new();
    map.insert("tag".to_string(), Value::Int(1));
    match val {
        EvalVal::Scalar(v) => {
            map.insert("err".to_string(), *v);
        }
        EvalVal::Composite(sub) => {
            for (suf, v) in sub {
                map.insert(join_leaf("err", suf), *v);
            }
        }
    }
    EvalVal::Composite(map)
}

fn extract_eval_prefix(map: &BTreeMap<String, Value>, prefix: &str) -> Option<EvalVal> {
    if let Some(v) = map.get(prefix) {
        return Some(EvalVal::Scalar(*v));
    }
    let dot_prefix = format!("{prefix}.");
    let mut sub = BTreeMap::new();
    for (k, v) in map {
        if let Some(rest) = k.strip_prefix(&dot_prefix) {
            sub.insert(rest.to_string(), *v);
        }
    }
    if !sub.is_empty() {
        Some(EvalVal::Composite(sub))
    } else {
        None
    }
}

fn match_pattern(
    scrut: &EvalVal,
    pattern: &blodus_ast::Pattern,
    module: &HirModule,
    caller_mod: Option<&str>,
    enums: &EnumTable,
) -> Option<Option<Vec<(String, EvalVal)>>> {
    match &pattern.kind {
        PatternKind::Wildcard => Some(Some(Vec::new())),
        PatternKind::BoolLit(b) => {
            let EvalVal::Scalar(Value::Bool(v)) = scrut else {
                return None;
            };
            Some((*v == *b).then(Vec::new))
        }
        PatternKind::IntLit(n) => {
            let EvalVal::Scalar(Value::Int(v)) = scrut else {
                return None;
            };
            Some((*v == *n as i128).then(Vec::new))
        }
        PatternKind::Variant { path, bindings } => match scrut {
            EvalVal::Scalar(Value::Int(v)) => {
                let id = enums.lookup_id(&path.join("::"))?;
                Some((*v == id).then(Vec::new))
            }
            EvalVal::Scalar(_) => None,
            EvalVal::Composite(map) => {
                let Value::Int(tag) = *map.get("tag")? else {
                    return None;
                };
                let path_strs: Vec<&str> = path.iter().map(String::as_str).collect();
                match path_strs.as_slice() {
                    ["Some"] | ["Option", "Some"] => {
                        if tag != 1 {
                            return Some(None);
                        }
                        let mut out = Vec::new();
                        if let Some(b) = bindings.first() {
                            if let PatternBindingKind::Ident(b_name) = &b.kind {
                                let val = extract_eval_prefix(map, "some")
                                    .unwrap_or(EvalVal::Scalar(Value::Int(0)));
                                out.push((b_name.clone(), val));
                            }
                        }
                        Some(Some(out))
                    }
                    ["None"] | ["Option", "None"] => Some((tag == 0).then(Vec::new)),
                    ["Ok"] | ["Result", "Ok"] => {
                        if tag != 0 {
                            return Some(None);
                        }
                        let mut out = Vec::new();
                        if let Some(b) = bindings.first() {
                            if let PatternBindingKind::Ident(b_name) = &b.kind {
                                let val = extract_eval_prefix(map, "ok")
                                    .unwrap_or(EvalVal::Scalar(Value::Int(0)));
                                out.push((b_name.clone(), val));
                            }
                        }
                        Some(Some(out))
                    }
                    ["Err"] | ["Result", "Err"] => {
                        if tag != 1 {
                            return Some(None);
                        }
                        let mut out = Vec::new();
                        if let Some(b) = bindings.first() {
                            if let PatternBindingKind::Ident(b_name) = &b.kind {
                                let val = extract_eval_prefix(map, "err")
                                    .unwrap_or(EvalVal::Scalar(Value::Int(0)));
                                out.push((b_name.clone(), val));
                            }
                        }
                        Some(Some(out))
                    }
                    _ => {
                        let Ok(Some((ResolvedType::Enum { variants, .. }, vi))) =
                            resolve_enum_variant_info(module, caller_mod, path)
                        else {
                            return None;
                        };
                        if tag != vi as i128 {
                            return Some(None);
                        }
                        let mut out = Vec::new();
                        for (fi, b) in bindings.iter().enumerate() {
                            if fi >= variants[vi].fields.len() {
                                return None;
                            }
                            if let PatternBindingKind::Ident(b_name) = &b.kind {
                                let prefix = format!("v{vi}.{fi}");
                                let val = extract_eval_prefix(map, &prefix)
                                    .unwrap_or(EvalVal::Scalar(Value::Int(0)));
                                out.push((b_name.clone(), val));
                            }
                        }
                        Some(Some(out))
                    }
                }
            }
        },
    }
}
