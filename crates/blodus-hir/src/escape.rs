//! Análisis de flujo de escape y procedencia (`E3008`) para `Arena` y slices/cadenas.

use std::collections::{BTreeMap, BTreeSet};

use blodus_ast::{
    BaseType, Diagnostic, DiagnosticPhase, PatternBindingKind, PatternKind, Span, TypeExpr,
};

use crate::effects::resolve_callee;
use crate::hir::{
    HirBlock, HirExpr, HirExprKind, HirFunction, HirMatchArmBody, HirModule, HirNode, HirNodeKind,
    HirStmt, HirStmtKind, HirSystem, NodeId,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Prov {
    Static,
    Param,
    LocalArena(usize),
    LocalStack,
}

impl Prov {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Prov::LocalStack, _) | (_, Prov::LocalStack) => Prov::LocalStack,
            (Prov::LocalArena(d1), Prov::LocalArena(d2)) => Prov::LocalArena(d1.max(d2)),
            (Prov::LocalArena(d), _) | (_, Prov::LocalArena(d)) => Prov::LocalArena(d),
            (Prov::Param, _) | (_, Prov::Param) => Prov::Param,
            (Prov::Static, Prov::Static) => Prov::Static,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ExprTy {
    Scalar,
    Str,
    Arena,
    Slice(Box<ExprTy>),
    Option(Box<ExprTy>),
    Result(Box<ExprTy>, Box<ExprTy>),
    Struct(NodeId),
    Enum(NodeId),
    Component(NodeId),
    QueryEntity(NodeId),
    Unknown,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct EvalVal {
    prov: Prov,
    err_prov: Prov,
    ty: ExprTy,
}

impl EvalVal {
    fn scalar() -> Self {
        Self {
            prov: Prov::Static,
            err_prov: Prov::Static,
            ty: ExprTy::Scalar,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct VarEntry {
    prov: Prov,
    err_prov: Prov,
    decl_depth: usize,
    is_param: bool,
    ty: ExprTy,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Env {
    scopes: Vec<BTreeMap<String, VarEntry>>,
}

impl Env {
    fn new() -> Self {
        Self {
            scopes: vec![BTreeMap::new()],
        }
    }

    fn push(&mut self) {
        self.scopes.push(BTreeMap::new());
    }

    fn pop(&mut self) {
        if self.scopes.len() > 1 {
            self.scopes.pop();
        }
    }

    fn insert(&mut self, name: String, entry: VarEntry) {
        if let Some(top) = self.scopes.last_mut() {
            top.insert(name, entry);
        }
    }

    fn lookup(&self, name: &str) -> Option<&VarEntry> {
        for scope in self.scopes.iter().rev() {
            if let Some(entry) = scope.get(name) {
                return Some(entry);
            }
        }
        None
    }

    fn lookup_mut(&mut self, name: &str) -> Option<&mut VarEntry> {
        for scope in self.scopes.iter_mut().rev() {
            if let Some(entry) = scope.get_mut(name) {
                return Some(entry);
            }
        }
        None
    }

    fn join_from(&mut self, other: &Env) {
        let len = self.scopes.len().min(other.scopes.len());
        for i in 0..len {
            for (k, v) in &mut self.scopes[i] {
                if let Some(ov) = other.scopes[i].get(k) {
                    v.prov = v.prov.join(ov.prov);
                    v.err_prov = v.err_prov.join(ov.err_prov);
                }
            }
        }
    }
}

/// Verifica reglas de escape anti-dangling (`E3008`) en todas las funciones y sistemas del módulo.
pub fn check_escapes(module: &HirModule) -> Vec<Diagnostic> {
    let mut analyzer = EscapeAnalyzer {
        module,
        diagnostics: Vec::new(),
    };
    analyzer.run();
    analyzer.diagnostics
}

struct EscapeAnalyzer<'a> {
    module: &'a HirModule,
    diagnostics: Vec<Diagnostic>,
}

impl<'a> EscapeAnalyzer<'a> {
    fn run(&mut self) {
        for id in &self.module.order {
            let Some(node) = self.module.get(id) else {
                continue;
            };
            match &node.kind {
                HirNodeKind::Function(f) => self.check_function(node, f),
                HirNodeKind::System(s) => self.check_system(node, s),
                HirNodeKind::Type(_)
                | HirNodeKind::Struct(_)
                | HirNodeKind::Enum(_)
                | HirNodeKind::Component(_) => {}
            }
        }
    }

    fn check_function(&mut self, node: &HirNode, func: &HirFunction) {
        let caller_mod = node.hot_module.as_deref();
        let mut env = Env::new();
        for p in &func.params {
            let ty = self.resolve_type_expr(caller_mod, &p.ty);
            let prov = if self.expr_ty_has_ref(&ty) {
                Prov::Param
            } else {
                Prov::Static
            };
            let err_prov = if self.expr_ty_has_err_ref(&ty) {
                Prov::Param
            } else {
                Prov::Static
            };
            env.insert(
                p.name.clone(),
                VarEntry {
                    prov,
                    err_prov,
                    decl_depth: 0,
                    is_param: true,
                    ty,
                },
            );
        }

        let mut ctx = FnCtx {
            fn_id: &node.id,
            caller_mod,
            arena_depth: 0,
        };
        let mut diags = Vec::new();
        let _ = self.check_block(&mut ctx, &func.body, &mut env, &mut diags);
        self.diagnostics.extend(diags);
    }

    fn check_system(&mut self, node: &HirNode, sys: &HirSystem) {
        let caller_mod = node.hot_module.as_deref();
        let mut env = Env::new();
        for p in &sys.params {
            let ty = self.resolve_type_expr(caller_mod, &p.ty);
            let prov = if self.expr_ty_has_ref(&ty) {
                Prov::Param
            } else {
                Prov::Static
            };
            let err_prov = if self.expr_ty_has_err_ref(&ty) {
                Prov::Param
            } else {
                Prov::Static
            };
            env.insert(
                p.name.clone(),
                VarEntry {
                    prov,
                    err_prov,
                    decl_depth: 0,
                    is_param: true,
                    ty,
                },
            );
        }

        let mut ctx = FnCtx {
            fn_id: &node.id,
            caller_mod,
            arena_depth: 0,
        };
        let mut diags = Vec::new();
        let _ = self.check_block(&mut ctx, &sys.body, &mut env, &mut diags);
        self.diagnostics.extend(diags);
    }

    fn emit_e3008(
        &self,
        fn_id: &NodeId,
        span: Span,
        message: impl Into<String>,
        diags: &mut Vec<Diagnostic>,
    ) {
        diags.push(
            Diagnostic::error(DiagnosticPhase::Hir, "E3008", span, message)
                .with_kind("dangling_escape")
                .with_node_id(fn_id.as_str()),
        );
    }

    fn check_block(
        &self,
        ctx: &mut FnCtx<'_>,
        block: &HirBlock,
        env: &mut Env,
        diags: &mut Vec<Diagnostic>,
    ) -> bool {
        env.push();
        let mut diverges = false;
        for stmt in &block.stmts {
            if self.check_stmt(ctx, stmt, env, diags) {
                diverges = true;
            }
        }
        env.pop();
        diverges
    }

    fn check_stmt(
        &self,
        ctx: &mut FnCtx<'_>,
        stmt: &HirStmt,
        env: &mut Env,
        diags: &mut Vec<Diagnostic>,
    ) -> bool {
        match &stmt.kind {
            HirStmtKind::Let {
                name, ty, value, ..
            } => {
                let val = self.eval_expr(ctx, value, env, diags);
                let bound_ty = if let Some(ann) = ty {
                    self.resolve_type_expr(ctx.caller_mod, ann)
                } else {
                    val.ty
                };
                let effective_prov = if self.expr_ty_has_ref(&bound_ty) {
                    val.prov
                } else {
                    Prov::Static
                };
                let effective_err_prov = if self.expr_ty_has_err_ref(&bound_ty) {
                    val.err_prov
                } else {
                    Prov::Static
                };
                env.insert(
                    name.clone(),
                    VarEntry {
                        prov: effective_prov,
                        err_prov: effective_err_prov,
                        decl_depth: ctx.arena_depth,
                        is_param: false,
                        ty: bound_ty,
                    },
                );
                false
            }
            HirStmtKind::Assign { target, value } => {
                let val = self.eval_expr(ctx, value, env, diags);
                let _ = self.eval_expr(ctx, target, env, diags);
                let overwrite_whole = matches!(target.kind, HirExprKind::Ident(_));
                self.propagate_to_target(
                    ctx,
                    target,
                    val.prov,
                    val.err_prov,
                    self.expr_ty_has_ref(&val.ty),
                    self.expr_ty_has_err_ref(&val.ty),
                    overwrite_whole,
                    &stmt.span,
                    env,
                    diags,
                );
                false
            }
            HirStmtKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                let _ = self.eval_expr(ctx, condition, env, diags);
                let pre_env = env.clone();

                let mut then_env = pre_env.clone();
                let d_then = self.check_block(ctx, then_branch, &mut then_env, diags);

                let (d_else, else_env) = if let Some(els) = else_branch {
                    let mut e_env = pre_env;
                    let d = self.check_block(ctx, els, &mut e_env, diags);
                    (d, e_env)
                } else {
                    (false, pre_env)
                };

                match (d_then, d_else) {
                    (true, false) => *env = else_env,
                    (false, true) => *env = then_env,
                    _ => {
                        *env = then_env;
                        env.join_from(&else_env);
                    }
                }
                d_then && d_else
            }
            HirStmtKind::While {
                condition,
                invariants,
                decreases,
                body,
            } => {
                let _ = self.eval_expr(ctx, condition, env, diags);
                for inv in invariants {
                    let _ = self.eval_expr(ctx, inv, env, diags);
                }
                if let Some(dec) = decreases {
                    let _ = self.eval_expr(ctx, dec, env, diags);
                }

                self.check_loop_fixed_point(ctx, env, diags, |this, ctx, loop_env, loop_diags| {
                    let _ = this.eval_expr(ctx, condition, loop_env, loop_diags);
                    let _ = this.check_block(ctx, body, loop_env, loop_diags);
                });
                false
            }
            HirStmtKind::For {
                binding,
                start,
                end,
                invariants,
                decreases,
                body,
            } => {
                let _ = self.eval_expr(ctx, start, env, diags);
                let _ = self.eval_expr(ctx, end, env, diags);
                for inv in invariants {
                    let _ = self.eval_expr(ctx, inv, env, diags);
                }
                if let Some(dec) = decreases {
                    let _ = self.eval_expr(ctx, dec, env, diags);
                }

                self.check_loop_fixed_point(ctx, env, diags, |this, ctx, loop_env, loop_diags| {
                    loop_env.push();
                    loop_env.insert(
                        binding.clone(),
                        VarEntry {
                            prov: Prov::Static,
                            err_prov: Prov::Static,
                            decl_depth: ctx.arena_depth,
                            is_param: false,
                            ty: ExprTy::Scalar,
                        },
                    );
                    let _ = this.check_block(ctx, body, loop_env, loop_diags);
                    loop_env.pop();
                });
                false
            }
            HirStmtKind::ParallelFor {
                binding,
                iterable,
                body,
            } => {
                let elem_ty = if iterable == "query" {
                    ExprTy::QueryEntity(ctx.fn_id.clone())
                } else if let Some(info) = env.lookup(iterable) {
                    match &info.ty {
                        ExprTy::Slice(elem) => (**elem).clone(),
                        _ => ExprTy::Unknown,
                    }
                } else {
                    ExprTy::Unknown
                };
                let iter_prov = env.lookup(iterable).map(|e| e.prov).unwrap_or(Prov::Static);
                let iter_err_prov = env
                    .lookup(iterable)
                    .map(|e| e.err_prov)
                    .unwrap_or(Prov::Static);

                self.check_loop_fixed_point(ctx, env, diags, |this, ctx, loop_env, loop_diags| {
                    loop_env.push();
                    loop_env.insert(
                        binding.clone(),
                        VarEntry {
                            prov: if this.expr_ty_has_ref(&elem_ty) {
                                iter_prov
                            } else {
                                Prov::Static
                            },
                            err_prov: if this.expr_ty_has_err_ref(&elem_ty) {
                                iter_err_prov
                            } else {
                                Prov::Static
                            },
                            decl_depth: ctx.arena_depth,
                            is_param: false,
                            ty: elem_ty.clone(),
                        },
                    );
                    let _ = this.check_block(ctx, body, loop_env, loop_diags);
                    loop_env.pop();
                });
                false
            }
            HirStmtKind::Arena {
                name,
                capacity,
                body,
            } => {
                if let Some(cap) = capacity {
                    let _ = self.eval_expr(ctx, cap, env, diags);
                }
                ctx.arena_depth += 1;
                env.push();
                env.insert(
                    name.clone(),
                    VarEntry {
                        prov: Prov::LocalArena(ctx.arena_depth),
                        err_prov: Prov::Static,
                        decl_depth: ctx.arena_depth,
                        is_param: false,
                        ty: ExprTy::Arena,
                    },
                );
                let diverges = self.check_block(ctx, body, env, diags);
                env.pop();
                ctx.arena_depth -= 1;
                diverges
            }
            HirStmtKind::Return(opt_expr) => {
                if let Some(expr) = opt_expr {
                    let val = self.eval_expr(ctx, expr, env, diags);
                    if self.expr_ty_contains_arena(&val.ty) {
                        self.emit_e3008(
                            ctx.fn_id,
                            stmt.span.clone(),
                            "Escape de arena (dangling_escape): no se puede retornar un manejador 'Arena'",
                            diags,
                        );
                    } else {
                        match val.prov.join(val.err_prov) {
                            Prov::LocalStack => {
                                self.emit_e3008(
                                    ctx.fn_id,
                                    stmt.span.clone(),
                                    "Escape de pila local (dangling_escape): no se puede retornar una referencia a un literal de array local",
                                    diags,
                                );
                            }
                            Prov::LocalArena(depth) => {
                                self.emit_e3008(
                                    ctx.fn_id,
                                    stmt.span.clone(),
                                    format!(
                                        "Escape de arena local (dangling_escape): no se puede retornar un valor asignado en una arena local (profundidad {depth})"
                                    ),
                                    diags,
                                );
                            }
                            Prov::Static | Prov::Param => {}
                        }
                    }
                }
                true
            }
            HirStmtKind::Expr(expr) => {
                let _ = self.eval_expr(ctx, expr, env, diags);
                false
            }
        }
    }

    fn check_loop_fixed_point<F>(
        &self,
        ctx: &mut FnCtx<'_>,
        env: &mut Env,
        diags: &mut Vec<Diagnostic>,
        mut step: F,
    ) where
        F: FnMut(&Self, &mut FnCtx<'_>, &mut Env, &mut Vec<Diagnostic>),
    {
        let mut cur_env = env.clone();
        loop {
            let mut pass_env = cur_env.clone();
            let mut scratch_diags = Vec::new();
            step(self, ctx, &mut pass_env, &mut scratch_diags);

            let mut next_env = cur_env.clone();
            next_env.join_from(&pass_env);

            if next_env == cur_env {
                *env = next_env;
                diags.extend(scratch_diags);
                break;
            }
            cur_env = next_env;
        }
    }

    fn eval_expr(
        &self,
        ctx: &mut FnCtx<'_>,
        expr: &HirExpr,
        env: &mut Env,
        diags: &mut Vec<Diagnostic>,
    ) -> EvalVal {
        match &expr.kind {
            HirExprKind::IntLit(_) | HirExprKind::FloatLit(_) | HirExprKind::BoolLit(_) => {
                EvalVal::scalar()
            }
            HirExprKind::StringLit(_) => EvalVal {
                prov: Prov::Static,
                err_prov: Prov::Static,
                ty: ExprTy::Str,
            },
            HirExprKind::Ident(name) => {
                if let Some(entry) = env.lookup(name) {
                    EvalVal {
                        prov: entry.prov,
                        err_prov: entry.err_prov,
                        ty: entry.ty.clone(),
                    }
                } else if name == "None" {
                    EvalVal {
                        prov: Prov::Static,
                        err_prov: Prov::Static,
                        ty: ExprTy::Option(Box::new(ExprTy::Unknown)),
                    }
                } else {
                    EvalVal {
                        prov: Prov::Static,
                        err_prov: Prov::Static,
                        ty: ExprTy::Unknown,
                    }
                }
            }
            HirExprKind::Path(segs) => {
                if segs.len() >= 2 {
                    if let Some(enum_id) =
                        self.resolve_enum_path(ctx.caller_mod, &segs[..segs.len() - 1])
                    {
                        return EvalVal {
                            prov: Prov::Static,
                            err_prov: Prov::Static,
                            ty: ExprTy::Enum(enum_id),
                        };
                    }
                    if segs.as_slice() == ["Option", "None"] {
                        return EvalVal {
                            prov: Prov::Static,
                            err_prov: Prov::Static,
                            ty: ExprTy::Option(Box::new(ExprTy::Unknown)),
                        };
                    }
                }
                EvalVal::scalar()
            }
            HirExprKind::Unary { expr: inner, .. } => {
                let _ = self.eval_expr(ctx, inner, env, diags);
                EvalVal::scalar()
            }
            HirExprKind::Binary { left, right, .. } => {
                let _ = self.eval_expr(ctx, left, env, diags);
                let _ = self.eval_expr(ctx, right, env, diags);
                EvalVal::scalar()
            }
            HirExprKind::FieldAccess { object, field } => {
                let obj = self.eval_expr(ctx, object, env, diags);
                let field_ty = self.resolve_field_ty(&obj.ty, field);
                let prov = if self.expr_ty_has_ref(&field_ty) {
                    obj.prov
                } else {
                    Prov::Static
                };
                let err_prov = if self.expr_ty_has_err_ref(&field_ty) {
                    obj.prov
                } else {
                    Prov::Static
                };
                EvalVal {
                    prov,
                    err_prov,
                    ty: field_ty,
                }
            }
            HirExprKind::Index { object, index } => {
                let obj = self.eval_expr(ctx, object, env, diags);
                let _ = self.eval_expr(ctx, index, env, diags);
                let elem_ty = match obj.ty {
                    ExprTy::Slice(elem) => *elem,
                    _ => ExprTy::Unknown,
                };
                let prov = if self.expr_ty_has_ref(&elem_ty) {
                    obj.prov
                } else {
                    Prov::Static
                };
                let err_prov = if self.expr_ty_has_err_ref(&elem_ty) {
                    obj.prov
                } else {
                    Prov::Static
                };
                EvalVal {
                    prov,
                    err_prov,
                    ty: elem_ty,
                }
            }
            HirExprKind::ArrayLit(elems) => {
                let mut elem_ty = ExprTy::Unknown;
                for (i, el) in elems.iter().enumerate() {
                    let v = self.eval_expr(ctx, el, env, diags);
                    if i == 0 {
                        elem_ty = v.ty;
                    }
                }
                EvalVal {
                    prov: Prov::LocalStack,
                    err_prov: Prov::Static,
                    ty: ExprTy::Slice(Box::new(elem_ty)),
                }
            }
            HirExprKind::Range { start, end } => {
                let _ = self.eval_expr(ctx, start, env, diags);
                let _ = self.eval_expr(ctx, end, env, diags);
                EvalVal::scalar()
            }
            HirExprKind::Quantifier {
                binding,
                domain,
                body,
                ..
            } => {
                let _ = self.eval_expr(ctx, domain, env, diags);
                env.push();
                env.insert(
                    binding.clone(),
                    VarEntry {
                        prov: Prov::Static,
                        err_prov: Prov::Static,
                        decl_depth: ctx.arena_depth,
                        is_param: false,
                        ty: ExprTy::Scalar,
                    },
                );
                let _ = self.eval_expr(ctx, body, env, diags);
                env.pop();
                EvalVal::scalar()
            }
            HirExprKind::StructLit { path, fields } => {
                let struct_ty = self
                    .resolve_struct_path(ctx.caller_mod, path)
                    .map(ExprTy::Struct)
                    .unwrap_or(ExprTy::Unknown);
                let mut joined = Prov::Static;
                for f in fields {
                    let fv = self.eval_expr(ctx, &f.value, env, diags);
                    joined = joined.join(fv.prov).join(fv.err_prov);
                }
                if self.expr_ty_has_ref(&struct_ty) {
                    EvalVal {
                        prov: joined,
                        err_prov: Prov::Static,
                        ty: struct_ty,
                    }
                } else {
                    EvalVal {
                        prov: Prov::Static,
                        err_prov: Prov::Static,
                        ty: struct_ty,
                    }
                }
            }
            HirExprKind::Call { callee, args } => {
                self.eval_call(ctx, expr, callee, args, env, diags)
            }
            HirExprKind::Match { scrutinee, arms } => {
                let scrut = self.eval_expr(ctx, scrutinee, env, diags);
                let pre_env = env.clone();
                let mut merged_env: Option<Env> = None;
                let mut res_prov: Option<Prov> = None;
                let mut res_err_prov: Option<Prov> = None;
                let mut res_ty: Option<ExprTy> = None;

                for arm in arms {
                    let mut arm_env = pre_env.clone();
                    arm_env.push();
                    self.bind_pattern(
                        &arm.pattern.kind,
                        scrut.prov,
                        scrut.err_prov,
                        &scrut.ty,
                        ctx.arena_depth,
                        &mut arm_env,
                    );

                    let (arm_val, arm_div) = match &arm.body {
                        HirMatchArmBody::Expr(e) => {
                            let v = self.eval_expr(ctx, e, &mut arm_env, diags);
                            (v, false)
                        }
                        HirMatchArmBody::Block(b) => {
                            let d = self.check_block(ctx, b, &mut arm_env, diags);
                            (EvalVal::scalar(), d)
                        }
                    };
                    arm_env.pop();

                    if !arm_div {
                        res_ty = Some(match res_ty {
                            None => arm_val.ty,
                            Some(prev) => Self::merge_expr_ty(prev, arm_val.ty),
                        });
                        res_prov = Some(match res_prov {
                            None => arm_val.prov,
                            Some(prev) => prev.join(arm_val.prov),
                        });
                        res_err_prov = Some(match res_err_prov {
                            None => arm_val.err_prov,
                            Some(prev) => prev.join(arm_val.err_prov),
                        });
                        match &mut merged_env {
                            None => merged_env = Some(arm_env),
                            Some(m) => m.join_from(&arm_env),
                        }
                    }
                }

                if let Some(m) = merged_env {
                    *env = m;
                }

                let final_ty = res_ty.unwrap_or(ExprTy::Scalar);
                let final_prov = if self.expr_ty_has_ref(&final_ty) {
                    res_prov.unwrap_or(Prov::Static)
                } else {
                    Prov::Static
                };
                let final_err_prov = if self.expr_ty_has_err_ref(&final_ty) {
                    res_err_prov.unwrap_or(Prov::Static)
                } else {
                    Prov::Static
                };
                EvalVal {
                    prov: final_prov,
                    err_prov: final_err_prov,
                    ty: final_ty,
                }
            }
            HirExprKind::Try { expr: inner } => {
                let val = self.eval_expr(ctx, inner, env, diags);
                match val.ty {
                    ExprTy::Option(inner_ty) => {
                        let prov = if self.expr_ty_has_ref(&inner_ty) {
                            val.prov
                        } else {
                            Prov::Static
                        };
                        let err_prov = if self.expr_ty_has_err_ref(&inner_ty) {
                            val.prov
                        } else {
                            Prov::Static
                        };
                        EvalVal {
                            prov,
                            err_prov,
                            ty: *inner_ty,
                        }
                    }
                    ExprTy::Result(ok_ty, err_ty) => {
                        if self.expr_ty_contains_arena(&err_ty) {
                            self.emit_e3008(
                                ctx.fn_id,
                                expr.span.clone(),
                                "Escape de arena (dangling_escape): el operador '?' no puede retornar un manejador 'Arena' en 'Err'",
                                diags,
                            );
                        } else {
                            match val.err_prov {
                                Prov::LocalStack => {
                                    self.emit_e3008(
                                        ctx.fn_id,
                                        expr.span.clone(),
                                        "Escape de pila local (dangling_escape): el operador '?' no puede retornar una referencia a un literal de array local en 'Err'",
                                        diags,
                                    );
                                }
                                Prov::LocalArena(depth) => {
                                    self.emit_e3008(
                                        ctx.fn_id,
                                        expr.span.clone(),
                                        format!(
                                            "Escape de arena local (dangling_escape): el operador '?' no puede retornar un valor asignado en una arena local (profundidad {depth}) en 'Err'"
                                        ),
                                        diags,
                                    );
                                }
                                Prov::Static | Prov::Param => {}
                            }
                        }
                        let prov = if self.expr_ty_has_ref(&ok_ty) {
                            val.prov
                        } else {
                            Prov::Static
                        };
                        let err_prov = if self.expr_ty_has_err_ref(&ok_ty) {
                            val.prov
                        } else {
                            Prov::Static
                        };
                        EvalVal {
                            prov,
                            err_prov,
                            ty: *ok_ty,
                        }
                    }
                    ExprTy::Unknown => {
                        match val.err_prov {
                            Prov::LocalStack => {
                                self.emit_e3008(
                                    ctx.fn_id,
                                    expr.span.clone(),
                                    "Escape de pila local (dangling_escape): el operador '?' no puede retornar una referencia local en 'Err'",
                                    diags,
                                );
                            }
                            Prov::LocalArena(depth) => {
                                self.emit_e3008(
                                    ctx.fn_id,
                                    expr.span.clone(),
                                    format!(
                                        "Escape de arena local (dangling_escape): el operador '?' no puede retornar un valor de arena local (profundidad {depth}) en 'Err'"
                                    ),
                                    diags,
                                );
                            }
                            Prov::Static | Prov::Param => {}
                        }
                        EvalVal {
                            prov: val.prov,
                            err_prov: Prov::Static,
                            ty: ExprTy::Unknown,
                        }
                    }
                    _ => EvalVal::scalar(),
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn propagate_to_target(
        &self,
        ctx: &FnCtx<'_>,
        target: &HirExpr,
        val_prov: Prov,
        val_err_prov: Prov,
        val_has_ref: bool,
        val_has_err_ref: bool,
        overwrite_whole: bool,
        span: &Span,
        env: &mut Env,
        diags: &mut Vec<Diagnostic>,
    ) {
        let Some(root_name) = Self::extract_root_ident(target) else {
            return;
        };
        let Some(info) = env.lookup(root_name).cloned() else {
            return;
        };
        let combined = val_prov.join(val_err_prov);
        if info.is_param && combined == Prov::LocalStack {
            self.emit_e3008(
                ctx.fn_id,
                span.clone(),
                format!(
                    "Escape de memoria local (dangling_escape): no se puede asignar un slice de pila local al parámetro '{root_name}'"
                ),
                diags,
            );
        }
        if let Prov::LocalArena(val_depth) = combined {
            if val_depth > info.decl_depth {
                self.emit_e3008(
                    ctx.fn_id,
                    span.clone(),
                    format!(
                        "Escape de arena local (dangling_escape): no se puede asignar un dato de arena de profundidad {val_depth} a '{root_name}' (declarado en profundidad {})",
                        info.decl_depth
                    ),
                    diags,
                );
            }
        }
        if let Some(entry) = env.lookup_mut(root_name) {
            let effective_val_prov = if val_has_ref { val_prov } else { Prov::Static };
            let effective_err_prov = if val_has_err_ref {
                val_err_prov
            } else {
                Prov::Static
            };
            if overwrite_whole {
                entry.prov = effective_val_prov;
                entry.err_prov = effective_err_prov;
            } else {
                entry.prov = entry.prov.join(effective_val_prov);
                entry.err_prov = entry.err_prov.join(effective_err_prov);
            }
        }
    }

    fn eval_call(
        &self,
        ctx: &mut FnCtx<'_>,
        call_expr: &HirExpr,
        callee: &HirExpr,
        args: &[HirExpr],
        env: &mut Env,
        diags: &mut Vec<Diagnostic>,
    ) -> EvalVal {
        let arg_results: Vec<EvalVal> = args
            .iter()
            .map(|a| self.eval_expr(ctx, a, env, diags))
            .collect();

        // 1. Llamada a función declarada en el módulo.
        if let Some(target_id) = resolve_callee(self.module, ctx.caller_mod, callee) {
            let (ret_ty, write_non_arena_params) = self
                .module
                .get(&target_id)
                .and_then(|node| match &node.kind {
                    HirNodeKind::Function(f) => {
                        let target_mod = node.hot_module.as_deref();
                        let ret = f
                            .return_type
                            .as_ref()
                            .map(|rt| self.resolve_type_expr(target_mod, rt))
                            .unwrap_or(ExprTy::Scalar);
                        let write_flags: Vec<bool> = f
                            .params
                            .iter()
                            .map(|p| {
                                if p.ty.access != Some(blodus_ast::AccessMode::Write) {
                                    return false;
                                }
                                let p_ty = self.resolve_type_expr(target_mod, &p.ty);
                                !self.expr_ty_contains_arena(&p_ty) && self.expr_ty_has_ref(&p_ty)
                            })
                            .collect();
                        Some((ret, write_flags))
                    }
                    _ => None,
                })
                .unwrap_or((ExprTy::Scalar, Vec::new()));

            for (i, is_write_target) in write_non_arena_params.iter().enumerate() {
                if !*is_write_target {
                    continue;
                }
                let Some(arg_expr) = args.get(i) else {
                    continue;
                };
                let mut incoming = Prov::Static;
                for (j, aval) in arg_results.iter().enumerate() {
                    if j != i && self.expr_ty_has_ref(&aval.ty) {
                        incoming = incoming.join(aval.prov).join(aval.err_prov);
                    }
                }
                if incoming != Prov::Static {
                    self.propagate_to_target(
                        ctx,
                        arg_expr,
                        incoming,
                        Prov::Static,
                        true,
                        false,
                        false,
                        &call_expr.span,
                        env,
                        diags,
                    );
                }
            }

            let mut joined = Prov::Static;
            for aval in &arg_results {
                if self.expr_ty_has_ref(&aval.ty) {
                    joined = joined.join(aval.prov).join(aval.err_prov);
                }
            }
            let prov = if self.expr_ty_has_ref(&ret_ty) {
                joined
            } else {
                Prov::Static
            };
            let err_prov = if self.expr_ty_has_err_ref(&ret_ty) {
                joined
            } else {
                Prov::Static
            };
            return EvalVal {
                prov,
                err_prov,
                ty: ret_ty,
            };
        }

        // 2. Constructor de variante `Enum::Variant(args...)` y `Option::Some` / `Result::Ok` / `Result::Err`.
        if let HirExprKind::Path(segs) = &callee.kind {
            if segs.len() >= 2 {
                if let Some(enum_id) =
                    self.resolve_enum_path(ctx.caller_mod, &segs[..segs.len() - 1])
                {
                    let enum_ty = ExprTy::Enum(enum_id);
                    if !self.expr_ty_has_ref(&enum_ty) {
                        return EvalVal {
                            prov: Prov::Static,
                            err_prov: Prov::Static,
                            ty: enum_ty,
                        };
                    }
                    let mut joined = Prov::Static;
                    for aval in &arg_results {
                        joined = joined.join(aval.prov).join(aval.err_prov);
                    }
                    return EvalVal {
                        prov: joined,
                        err_prov: Prov::Static,
                        ty: enum_ty,
                    };
                }
                let path_strs: Vec<&str> = segs.iter().map(String::as_str).collect();
                match path_strs.as_slice() {
                    ["Option", "Some"] => return self.eval_some_ctor(&arg_results),
                    ["Result", "Ok"] => return self.eval_ok_ctor(&arg_results),
                    ["Result", "Err"] => return self.eval_err_ctor(&arg_results),
                    _ => {}
                }
            }
        }

        // 3. Builtins de arena, strings y constructores cortos Option/Result.
        if let HirExprKind::Ident(name) = &callee.kind {
            if env.lookup(name).is_none() {
                match name.as_str() {
                    "Some" => return self.eval_some_ctor(&arg_results),
                    "Ok" => return self.eval_ok_ctor(&arg_results),
                    "Err" => return self.eval_err_ctor(&arg_results),
                    _ => {}
                }
            }
            match name.as_str() {
                "arena_alloc_array" => {
                    let a_prov = arg_results.first().map(|v| v.prov).unwrap_or(Prov::Param);
                    let init_prov = arg_results.get(2).map(|v| v.prov).unwrap_or(Prov::Static);
                    let elem_ty = arg_results
                        .get(2)
                        .map(|v| v.ty.clone())
                        .unwrap_or(ExprTy::Scalar);
                    return EvalVal {
                        prov: a_prov.join(init_prov),
                        err_prov: Prov::Static,
                        ty: ExprTy::Slice(Box::new(elem_ty)),
                    };
                }
                "arena_clone_str" | "arena_concat_str" => {
                    let a_prov = arg_results.first().map(|v| v.prov).unwrap_or(Prov::Param);
                    return EvalVal {
                        prov: a_prov,
                        err_prov: Prov::Static,
                        ty: ExprTy::Str,
                    };
                }
                "str_len" | "str_eq" | "str_starts_with" => {
                    return EvalVal::scalar();
                }
                _ => {}
            }
        }

        EvalVal::scalar()
    }

    fn eval_some_ctor(&self, arg_results: &[EvalVal]) -> EvalVal {
        let Some(v) = arg_results.first() else {
            return EvalVal {
                prov: Prov::Static,
                err_prov: Prov::Static,
                ty: ExprTy::Option(Box::new(ExprTy::Unknown)),
            };
        };
        let prov = if self.expr_ty_has_ref(&v.ty) {
            v.prov.join(v.err_prov)
        } else {
            Prov::Static
        };
        EvalVal {
            prov,
            err_prov: Prov::Static,
            ty: ExprTy::Option(Box::new(v.ty.clone())),
        }
    }

    fn eval_ok_ctor(&self, arg_results: &[EvalVal]) -> EvalVal {
        let Some(v) = arg_results.first() else {
            return EvalVal {
                prov: Prov::Static,
                err_prov: Prov::Static,
                ty: ExprTy::Result(Box::new(ExprTy::Unknown), Box::new(ExprTy::Unknown)),
            };
        };
        let prov = if self.expr_ty_has_ref(&v.ty) {
            v.prov.join(v.err_prov)
        } else {
            Prov::Static
        };
        EvalVal {
            prov,
            err_prov: Prov::Static,
            ty: ExprTy::Result(Box::new(v.ty.clone()), Box::new(ExprTy::Unknown)),
        }
    }

    fn eval_err_ctor(&self, arg_results: &[EvalVal]) -> EvalVal {
        let Some(v) = arg_results.first() else {
            return EvalVal {
                prov: Prov::Static,
                err_prov: Prov::Static,
                ty: ExprTy::Result(Box::new(ExprTy::Unknown), Box::new(ExprTy::Unknown)),
            };
        };
        let err_prov = if self.expr_ty_has_ref(&v.ty) {
            v.prov.join(v.err_prov)
        } else {
            Prov::Static
        };
        EvalVal {
            prov: Prov::Static,
            err_prov,
            ty: ExprTy::Result(Box::new(ExprTy::Unknown), Box::new(v.ty.clone())),
        }
    }

    fn bind_pattern(
        &self,
        pat: &PatternKind,
        scrut_prov: Prov,
        scrut_err_prov: Prov,
        scrut_ty: &ExprTy,
        arena_depth: usize,
        env: &mut Env,
    ) {
        let PatternKind::Variant { path, bindings } = pat else {
            return;
        };
        let path_strs: Vec<&str> = path.iter().map(String::as_str).collect();
        match scrut_ty {
            ExprTy::Option(inner_ty) => {
                if matches!(path_strs.as_slice(), ["Some"] | ["Option", "Some"]) {
                    if let Some(b) = bindings.first() {
                        if let PatternBindingKind::Ident(b_name) = &b.kind {
                            let ty = (**inner_ty).clone();
                            let prov = if self.expr_ty_has_ref(&ty) {
                                scrut_prov
                            } else {
                                Prov::Static
                            };
                            let err_prov = if self.expr_ty_has_err_ref(&ty) {
                                scrut_prov
                            } else {
                                Prov::Static
                            };
                            env.insert(
                                b_name.clone(),
                                VarEntry {
                                    prov,
                                    err_prov,
                                    decl_depth: arena_depth,
                                    is_param: false,
                                    ty,
                                },
                            );
                        }
                    }
                }
                return;
            }
            ExprTy::Result(ok_ty, err_ty) => {
                if matches!(path_strs.as_slice(), ["Ok"] | ["Result", "Ok"]) {
                    if let Some(b) = bindings.first() {
                        if let PatternBindingKind::Ident(b_name) = &b.kind {
                            let ty = (**ok_ty).clone();
                            let prov = if self.expr_ty_has_ref(&ty) {
                                scrut_prov
                            } else {
                                Prov::Static
                            };
                            let err_prov = if self.expr_ty_has_err_ref(&ty) {
                                scrut_prov
                            } else {
                                Prov::Static
                            };
                            env.insert(
                                b_name.clone(),
                                VarEntry {
                                    prov,
                                    err_prov,
                                    decl_depth: arena_depth,
                                    is_param: false,
                                    ty,
                                },
                            );
                        }
                    }
                } else if matches!(path_strs.as_slice(), ["Err"] | ["Result", "Err"]) {
                    if let Some(b) = bindings.first() {
                        if let PatternBindingKind::Ident(b_name) = &b.kind {
                            let ty = (**err_ty).clone();
                            let prov = if self.expr_ty_has_ref(&ty) {
                                scrut_err_prov
                            } else {
                                Prov::Static
                            };
                            let err_prov = if self.expr_ty_has_err_ref(&ty) {
                                scrut_err_prov
                            } else {
                                Prov::Static
                            };
                            env.insert(
                                b_name.clone(),
                                VarEntry {
                                    prov,
                                    err_prov,
                                    decl_depth: arena_depth,
                                    is_param: false,
                                    ty,
                                },
                            );
                        }
                    }
                }
                return;
            }
            _ => {}
        }
        let ExprTy::Enum(enum_id) = scrut_ty else {
            return;
        };
        let Some(node) = self.module.get(enum_id) else {
            return;
        };
        let HirNodeKind::Enum(enum_decl) = &node.kind else {
            return;
        };
        let Some(variant_name) = path.last() else {
            return;
        };
        let Some(variant) = enum_decl.variants.iter().find(|v| v.name == *variant_name) else {
            return;
        };
        let enum_mod = node.hot_module.as_deref();
        for (b, fty) in bindings.iter().zip(variant.fields.iter()) {
            if let PatternBindingKind::Ident(b_name) = &b.kind {
                let ty = self.resolve_type_expr(enum_mod, fty);
                let prov = if self.expr_ty_has_ref(&ty) {
                    scrut_prov
                } else {
                    Prov::Static
                };
                env.insert(
                    b_name.clone(),
                    VarEntry {
                        prov,
                        err_prov: Prov::Static,
                        decl_depth: arena_depth,
                        is_param: false,
                        ty,
                    },
                );
            }
        }
    }

    fn extract_root_ident(mut expr: &HirExpr) -> Option<&str> {
        loop {
            match &expr.kind {
                HirExprKind::Ident(name) => return Some(name.as_str()),
                HirExprKind::FieldAccess { object, .. } | HirExprKind::Index { object, .. } => {
                    expr = object;
                }
                _ => return None,
            }
        }
    }

    fn resolve_field_ty(&self, obj_ty: &ExprTy, field: &str) -> ExprTy {
        match obj_ty {
            ExprTy::Struct(id) => {
                let Some(node) = self.module.get(id) else {
                    return ExprTy::Unknown;
                };
                let fields = match &node.kind {
                    HirNodeKind::Struct(s) => &s.fields,
                    HirNodeKind::Type(t) => match &t.base_type {
                        BaseType::Struct(fields) => fields,
                        BaseType::Named(_) => return ExprTy::Unknown,
                    },
                    _ => return ExprTy::Unknown,
                };
                fields
                    .iter()
                    .find(|f| f.name == field)
                    .map(|f| self.resolve_type_expr(node.hot_module.as_deref(), &f.ty))
                    .unwrap_or(ExprTy::Unknown)
            }
            ExprTy::QueryEntity(sys_id) => {
                let Some(node) = self.module.get(sys_id) else {
                    return ExprTy::Unknown;
                };
                self.resolve_nominal_type_id(node.hot_module.as_deref(), field)
                    .map(ExprTy::Component)
                    .unwrap_or(ExprTy::Unknown)
            }
            ExprTy::Component(comp_id) => {
                let Some(node) = self.module.get(comp_id) else {
                    return ExprTy::Unknown;
                };
                let HirNodeKind::Component(c) = &node.kind else {
                    return ExprTy::Unknown;
                };
                c.fields
                    .iter()
                    .find(|f| f.name == field)
                    .map(|f| self.resolve_type_expr(node.hot_module.as_deref(), &f.ty))
                    .unwrap_or(ExprTy::Unknown)
            }
            _ => ExprTy::Unknown,
        }
    }

    fn resolve_type_expr(&self, caller_mod: Option<&str>, ty: &TypeExpr) -> ExprTy {
        let mut visited = BTreeSet::new();
        self.resolve_type_expr_inner(caller_mod, ty, &mut visited)
    }

    fn resolve_type_expr_inner(
        &self,
        caller_mod: Option<&str>,
        ty: &TypeExpr,
        visited: &mut BTreeSet<NodeId>,
    ) -> ExprTy {
        if let Some(elem) = ty.slice_elem() {
            return ExprTy::Slice(Box::new(
                self.resolve_type_expr_inner(caller_mod, elem, visited),
            ));
        }
        if ty.name == "Option" {
            return if ty.type_args.len() == 1 {
                ExprTy::Option(Box::new(self.resolve_type_expr_inner(
                    caller_mod,
                    &ty.type_args[0],
                    visited,
                )))
            } else {
                ExprTy::Unknown
            };
        }
        if ty.name == "Result" {
            return if ty.type_args.len() == 2 {
                ExprTy::Result(
                    Box::new(self.resolve_type_expr_inner(caller_mod, &ty.type_args[0], visited)),
                    Box::new(self.resolve_type_expr_inner(caller_mod, &ty.type_args[1], visited)),
                )
            } else {
                ExprTy::Unknown
            };
        }
        self.resolve_type_name_inner(caller_mod, &ty.name, visited)
    }

    fn resolve_type_name_inner(
        &self,
        caller_mod: Option<&str>,
        name: &str,
        visited: &mut BTreeSet<NodeId>,
    ) -> ExprTy {
        match name {
            "i8" | "i16" | "i32" | "i64" | "i128" | "isize" | "u8" | "u16" | "u32" | "u64"
            | "u128" | "usize" | "f32" | "f64" | "bool" => return ExprTy::Scalar,
            "str" | "String" => return ExprTy::Str,
            "Arena" => return ExprTy::Arena,
            _ => {}
        }

        if let Some(id) = self.resolve_nominal_type_id(caller_mod, name) {
            if !visited.insert(id.clone()) {
                return ExprTy::Unknown;
            }
            let node = self.module.get(&id).unwrap();
            let res = match &node.kind {
                HirNodeKind::Struct(_) => ExprTy::Struct(id.clone()),
                HirNodeKind::Enum(_) => ExprTy::Enum(id.clone()),
                HirNodeKind::Component(_) => ExprTy::Component(id.clone()),
                HirNodeKind::Type(t) => match &t.base_type {
                    BaseType::Struct(_) => ExprTy::Struct(id.clone()),
                    BaseType::Named(base) => {
                        self.resolve_type_name_inner(node.hot_module.as_deref(), base, visited)
                    }
                },
                HirNodeKind::Function(_) | HirNodeKind::System(_) => ExprTy::Unknown,
            };
            visited.remove(&id);
            return res;
        }

        ExprTy::Scalar
    }

    fn resolve_nominal_type_id(&self, caller_mod: Option<&str>, name: &str) -> Option<NodeId> {
        if let Some(mod_name) = caller_mod {
            let qualified = NodeId::new(format!("{mod_name}::{name}"));
            if let Some(node) = self.module.get(&qualified) {
                if matches!(
                    node.kind,
                    HirNodeKind::Type(_)
                        | HirNodeKind::Struct(_)
                        | HirNodeKind::Enum(_)
                        | HirNodeKind::Component(_)
                ) {
                    return Some(qualified);
                }
            }
        }
        let top = NodeId::new(name);
        if let Some(node) = self.module.get(&top) {
            if matches!(
                node.kind,
                HirNodeKind::Type(_)
                    | HirNodeKind::Struct(_)
                    | HirNodeKind::Enum(_)
                    | HirNodeKind::Component(_)
            ) {
                return Some(top);
            }
        }
        None
    }

    fn resolve_struct_path(&self, caller_mod: Option<&str>, path: &[String]) -> Option<NodeId> {
        let candidate = if path.len() == 1 {
            self.resolve_nominal_type_id(caller_mod, &path[0])?
        } else {
            NodeId::new(path.join("::"))
        };
        let node = self.module.get(&candidate)?;
        match &node.kind {
            HirNodeKind::Struct(_) => Some(candidate),
            HirNodeKind::Type(t) if matches!(t.base_type, BaseType::Struct(_)) => Some(candidate),
            _ => None,
        }
    }

    fn resolve_enum_path(&self, caller_mod: Option<&str>, path: &[String]) -> Option<NodeId> {
        let candidate = if path.len() == 1 {
            self.resolve_nominal_type_id(caller_mod, &path[0])?
        } else {
            NodeId::new(path.join("::"))
        };
        let node = self.module.get(&candidate)?;
        matches!(node.kind, HirNodeKind::Enum(_)).then_some(candidate)
    }

    fn expr_ty_has_err_ref(&self, ty: &ExprTy) -> bool {
        match ty {
            ExprTy::Result(_, err) => self.expr_ty_has_ref(err),
            ExprTy::Unknown => true,
            _ => false,
        }
    }

    fn merge_expr_ty(a: ExprTy, b: ExprTy) -> ExprTy {
        match (a, b) {
            (ExprTy::Unknown, other) | (other, ExprTy::Unknown) => other,
            (ExprTy::Option(x), ExprTy::Option(y)) => {
                ExprTy::Option(Box::new(Self::merge_expr_ty(*x, *y)))
            }
            (ExprTy::Result(ok1, err1), ExprTy::Result(ok2, err2)) => ExprTy::Result(
                Box::new(Self::merge_expr_ty(*ok1, *ok2)),
                Box::new(Self::merge_expr_ty(*err1, *err2)),
            ),
            (ExprTy::Slice(x), ExprTy::Slice(y)) => {
                ExprTy::Slice(Box::new(Self::merge_expr_ty(*x, *y)))
            }
            (x, _) => x,
        }
    }

    fn expr_ty_has_ref(&self, ty: &ExprTy) -> bool {
        let mut visited = BTreeSet::new();
        self.expr_ty_has_ref_inner(ty, &mut visited)
    }

    fn expr_ty_has_ref_inner(&self, ty: &ExprTy, visited: &mut BTreeSet<NodeId>) -> bool {
        match ty {
            ExprTy::Scalar => false,
            ExprTy::Str | ExprTy::Arena | ExprTy::Slice(_) | ExprTy::Unknown => true,
            ExprTy::Option(inner) => self.expr_ty_has_ref_inner(inner, visited),
            ExprTy::Result(ok, err) => {
                self.expr_ty_has_ref_inner(ok, visited) || self.expr_ty_has_ref_inner(err, visited)
            }
            ExprTy::Component(_) | ExprTy::QueryEntity(_) => false,
            ExprTy::Struct(id) => {
                if !visited.insert(id.clone()) {
                    return false;
                }
                let res = self.module.get(id).is_some_and(|node| {
                    let fields = match &node.kind {
                        HirNodeKind::Struct(s) => &s.fields,
                        HirNodeKind::Type(t) => match &t.base_type {
                            BaseType::Struct(f) => f,
                            BaseType::Named(_) => return false,
                        },
                        _ => return false,
                    };
                    fields.iter().any(|f| {
                        let ft = self.resolve_type_expr(node.hot_module.as_deref(), &f.ty);
                        self.expr_ty_has_ref_inner(&ft, visited)
                    })
                });
                visited.remove(id);
                res
            }
            ExprTy::Enum(id) => {
                if !visited.insert(id.clone()) {
                    return false;
                }
                let res = self.module.get(id).is_some_and(|node| {
                    let HirNodeKind::Enum(e) = &node.kind else {
                        return false;
                    };
                    e.variants.iter().any(|v| {
                        v.fields.iter().any(|fty| {
                            let ft = self.resolve_type_expr(node.hot_module.as_deref(), fty);
                            self.expr_ty_has_ref_inner(&ft, visited)
                        })
                    })
                });
                visited.remove(id);
                res
            }
        }
    }

    fn expr_ty_contains_arena(&self, ty: &ExprTy) -> bool {
        let mut visited = BTreeSet::new();
        self.expr_ty_contains_arena_inner(ty, &mut visited)
    }

    fn expr_ty_contains_arena_inner(&self, ty: &ExprTy, visited: &mut BTreeSet<NodeId>) -> bool {
        match ty {
            ExprTy::Arena => true,
            ExprTy::Slice(elem) => self.expr_ty_contains_arena_inner(elem, visited),
            ExprTy::Option(inner) => self.expr_ty_contains_arena_inner(inner, visited),
            ExprTy::Result(ok, err) => {
                self.expr_ty_contains_arena_inner(ok, visited)
                    || self.expr_ty_contains_arena_inner(err, visited)
            }
            ExprTy::Struct(id) => {
                if !visited.insert(id.clone()) {
                    return false;
                }
                let res = self.module.get(id).is_some_and(|node| {
                    let fields = match &node.kind {
                        HirNodeKind::Struct(s) => &s.fields,
                        HirNodeKind::Type(t) => match &t.base_type {
                            BaseType::Struct(f) => f,
                            BaseType::Named(_) => return false,
                        },
                        _ => return false,
                    };
                    fields.iter().any(|f| {
                        let ft = self.resolve_type_expr(node.hot_module.as_deref(), &f.ty);
                        self.expr_ty_contains_arena_inner(&ft, visited)
                    })
                });
                visited.remove(id);
                res
            }
            ExprTy::Enum(id) => {
                if !visited.insert(id.clone()) {
                    return false;
                }
                let res = self.module.get(id).is_some_and(|node| {
                    let HirNodeKind::Enum(e) = &node.kind else {
                        return false;
                    };
                    e.variants.iter().any(|v| {
                        v.fields.iter().any(|fty| {
                            let ft = self.resolve_type_expr(node.hot_module.as_deref(), fty);
                            self.expr_ty_contains_arena_inner(&ft, visited)
                        })
                    })
                });
                visited.remove(id);
                res
            }
            _ => false,
        }
    }
}

struct FnCtx<'a> {
    fn_id: &'a NodeId,
    caller_mod: Option<&'a str>,
    arena_depth: usize,
}
