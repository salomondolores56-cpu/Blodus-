//! Lowering HIR -> Cranelift IR (CLIF) compartido entre los backends JIT y AOT.

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

use blodus_ast::{BinaryOp, UnaryOp};
use blodus_hir::{
    resolve_callee, HirBlock, HirExpr, HirExprKind, HirFunction, HirModule, HirNodeKind, HirStmt,
    HirStmtKind, NodeId,
};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{AbiParam, BlockArg, FuncRef, InstBuilder, TrapCode, Type, Value};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Variable};
use cranelift_module::{FuncId, Linkage, Module};

use crate::error::CraneliftError;
use crate::runtime::{runtime_signature, RuntimeRegistry};
use crate::types::{resolve_type_expr, ScalarTy};

/// Modo de selección de funciones al compilar un módulo HIR con Cranelift.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompileMode {
    /// Exige `main()` de nivel superior sin parámetros y compila su cierre transitivo.
    Program,
    /// Compila todas las funciones declaradas en el módulo.
    Library,
}

#[derive(Debug, Clone)]
pub(crate) struct FnSig {
    pub(crate) params: Vec<ScalarTy>,
    pub(crate) ret: Option<ScalarTy>,
}

#[derive(Debug, Clone)]
pub(crate) struct DeclaredFn {
    pub(crate) func_id: FuncId,
    pub(crate) sig: FnSig,
    pub(crate) symbol: String,
}

/// Genera un nombre de símbolo determinista y seguro para cualquier `NodeId`.
pub(crate) fn symbol_name(id: &NodeId) -> String {
    format!("blodus_{}", id.as_str().replace("::", "__"))
}

/// Pasada 1 (declaración) y pasada 2 (definición) de todas las funciones seleccionadas.
pub(crate) fn declare_and_define<M: Module>(
    module: &mut M,
    hir: &HirModule,
    mode: CompileMode,
    registry: &RuntimeRegistry,
    linkage: Linkage,
) -> Result<BTreeMap<NodeId, DeclaredFn>, CraneliftError> {
    let plan = build_compile_plan(hir, mode)?;
    let ptr_ty = module.target_config().pointer_type();

    // Pasada 1: resolver firmas y declarar todas las funciones de usuario.
    let mut declared = BTreeMap::new();
    for id in &plan {
        let node = hir.get(id).ok_or_else(|| {
            CraneliftError::Codegen(format!("nodo HIR ausente durante declaración: {id}"))
        })?;
        let func = match &node.kind {
            HirNodeKind::Function(f) => f,
            HirNodeKind::System(_) => {
                return Err(CraneliftError::Unsupported(format!(
                    "system '{id}' aún no soportado en backend Cranelift"
                )));
            }
            HirNodeKind::Type(_) | HirNodeKind::Component(_) => continue,
        };

        let caller_mod = node.hot_module.as_deref();
        let mut params = Vec::with_capacity(func.params.len());
        let mut clif_sig = module.make_signature();
        for p in &func.params {
            let ty = resolve_type_expr(&p.ty, hir, caller_mod)?;
            clif_sig.params.push(AbiParam::new(ty.clif_type(ptr_ty)));
            params.push(ty);
        }
        let ret = match &func.return_type {
            Some(ret_ty) => {
                let ty = resolve_type_expr(ret_ty, hir, caller_mod)?;
                clif_sig.returns.push(AbiParam::new(ty.clif_type(ptr_ty)));
                Some(ty)
            }
            None => None,
        };

        let symbol = symbol_name(id);
        let func_id = module
            .declare_function(&symbol, linkage, &clif_sig)
            .map_err(|e| CraneliftError::Codegen(format!("{e:?}")))?;

        declared.insert(
            id.clone(),
            DeclaredFn {
                func_id,
                sig: FnSig { params, ret },
                symbol,
            },
        );
    }

    // Pasada 2: emitir el cuerpo en Cranelift IR reutilizando Context y FunctionBuilderContext.
    let mut ctx = module.make_context();
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut runtime_ids: HashMap<&'static str, FuncId> = HashMap::new();

    for id in &plan {
        let Some(node) = hir.get(id) else {
            continue;
        };
        let HirNodeKind::Function(func) = &node.kind else {
            continue;
        };
        let Some(decl) = declared.get(id) else {
            continue;
        };

        let clif_sig = build_clif_signature(module, &decl.sig);
        ctx.func.signature = clif_sig;

        {
            let builder = FunctionBuilder::new(&mut ctx.func, &mut fb_ctx);
            let lowerer = FunctionLowerer::new(
                builder,
                module,
                hir,
                &declared,
                registry,
                &mut runtime_ids,
                node.hot_module.as_deref(),
                decl.sig.ret,
            );
            lowerer.lower_function(func, &decl.sig)?;
        }

        module
            .define_function(decl.func_id, &mut ctx)
            .map_err(|e| CraneliftError::Codegen(format!("{e:?}")))?;
        module.clear_context(&mut ctx);
    }

    Ok(declared)
}

fn build_clif_signature<M: Module>(module: &M, sig: &FnSig) -> cranelift_codegen::ir::Signature {
    let ptr_ty = module.target_config().pointer_type();
    let mut clif_sig = module.make_signature();
    for p in &sig.params {
        clif_sig.params.push(AbiParam::new(p.clif_type(ptr_ty)));
    }
    if let Some(ret) = sig.ret {
        clif_sig.returns.push(AbiParam::new(ret.clif_type(ptr_ty)));
    }
    clif_sig
}

fn build_compile_plan(hir: &HirModule, mode: CompileMode) -> Result<Vec<NodeId>, CraneliftError> {
    match mode {
        CompileMode::Library => {
            let mut plan = Vec::new();
            for id in &hir.order {
                if let Some(node) = hir.get(id) {
                    match &node.kind {
                        HirNodeKind::Function(_) => plan.push(id.clone()),
                        HirNodeKind::System(_) => {
                            return Err(CraneliftError::Unsupported(format!(
                                "system '{id}' aún no soportado en backend Cranelift"
                            )));
                        }
                        HirNodeKind::Type(_) | HirNodeKind::Component(_) => {}
                    }
                }
            }
            Ok(plan)
        }
        CompileMode::Program => {
            let main_id = NodeId::from("main");
            let main_node = hir.get(&main_id).filter(|n| n.hot_module.is_none());
            let Some(main_node) = main_node else {
                return Err(CraneliftError::Unsupported(
                    "Se requiere una función 'main' de nivel superior sin parámetros".to_string(),
                ));
            };
            let HirNodeKind::Function(main_fn) = &main_node.kind else {
                return Err(CraneliftError::Unsupported(
                    "Se requiere una función 'main' de nivel superior sin parámetros".to_string(),
                ));
            };
            if !main_fn.params.is_empty() {
                return Err(CraneliftError::Unsupported(
                    "Se requiere una función 'main' de nivel superior sin parámetros".to_string(),
                ));
            }

            // Cierre transitivo de llamadas alcanzables desde `main`.
            let mut visited = BTreeSet::new();
            let mut queue = VecDeque::new();
            visited.insert(main_id.clone());
            queue.push_back(main_id);

            while let Some(cur_id) = queue.pop_front() {
                let Some(node) = hir.get(&cur_id) else {
                    continue;
                };
                match &node.kind {
                    HirNodeKind::Function(f) => {
                        let caller_mod = node.hot_module.as_deref();
                        let mut callees = Vec::new();
                        collect_block_callees(hir, caller_mod, &f.body, &mut callees);
                        for callee_id in callees {
                            if let Some(callee_node) = hir.get(&callee_id) {
                                if matches!(callee_node.kind, HirNodeKind::System(_)) {
                                    return Err(CraneliftError::Unsupported(format!(
                                        "llamada al system '{callee_id}' no soportada en backend Cranelift"
                                    )));
                                }
                            }
                            if visited.insert(callee_id.clone()) {
                                queue.push_back(callee_id);
                            }
                        }
                    }
                    HirNodeKind::System(_) => {
                        return Err(CraneliftError::Unsupported(format!(
                            "system '{cur_id}' aún no soportado en backend Cranelift"
                        )));
                    }
                    HirNodeKind::Type(_) | HirNodeKind::Component(_) => {}
                }
            }

            let mut plan = Vec::new();
            for id in &hir.order {
                if visited.contains(id) {
                    plan.push(id.clone());
                }
            }
            Ok(plan)
        }
    }
}

fn collect_block_callees(
    hir: &HirModule,
    caller_mod: Option<&str>,
    block: &HirBlock,
    out: &mut Vec<NodeId>,
) {
    for stmt in &block.stmts {
        match &stmt.kind {
            HirStmtKind::Let { value, .. } => collect_expr_callees(hir, caller_mod, value, out),
            HirStmtKind::Assign { target, value } => {
                collect_expr_callees(hir, caller_mod, target, out);
                collect_expr_callees(hir, caller_mod, value, out);
            }
            HirStmtKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                collect_expr_callees(hir, caller_mod, condition, out);
                collect_block_callees(hir, caller_mod, then_branch, out);
                if let Some(els) = else_branch {
                    collect_block_callees(hir, caller_mod, els, out);
                }
            }
            HirStmtKind::While {
                condition, body, ..
            } => {
                collect_expr_callees(hir, caller_mod, condition, out);
                collect_block_callees(hir, caller_mod, body, out);
            }
            HirStmtKind::For {
                start, end, body, ..
            } => {
                collect_expr_callees(hir, caller_mod, start, out);
                collect_expr_callees(hir, caller_mod, end, out);
                collect_block_callees(hir, caller_mod, body, out);
            }
            HirStmtKind::ParallelFor { body, .. } => {
                collect_block_callees(hir, caller_mod, body, out);
            }
            HirStmtKind::Return(Some(expr)) | HirStmtKind::Expr(expr) => {
                collect_expr_callees(hir, caller_mod, expr, out);
            }
            HirStmtKind::Return(None) => {}
        }
    }
}

fn collect_expr_callees(
    hir: &HirModule,
    caller_mod: Option<&str>,
    expr: &HirExpr,
    out: &mut Vec<NodeId>,
) {
    match &expr.kind {
        HirExprKind::Call { callee, args } => {
            if let Some(target_id) = resolve_callee(hir, caller_mod, callee) {
                out.push(target_id);
            }
            for arg in args {
                collect_expr_callees(hir, caller_mod, arg, out);
            }
        }
        HirExprKind::Unary { expr, .. } => collect_expr_callees(hir, caller_mod, expr, out),
        HirExprKind::Binary { left, right, .. } => {
            collect_expr_callees(hir, caller_mod, left, out);
            collect_expr_callees(hir, caller_mod, right, out);
        }
        HirExprKind::FieldAccess { object, .. } => {
            collect_expr_callees(hir, caller_mod, object, out);
        }
        HirExprKind::Quantifier { domain, body, .. } => {
            collect_expr_callees(hir, caller_mod, domain, out);
            collect_expr_callees(hir, caller_mod, body, out);
        }
        HirExprKind::ArrayLit(elems) => {
            for elem in elems {
                collect_expr_callees(hir, caller_mod, elem, out);
            }
        }
        HirExprKind::Index { object, index } => {
            collect_expr_callees(hir, caller_mod, object, out);
            collect_expr_callees(hir, caller_mod, index, out);
        }
        HirExprKind::Range { start, end } => {
            collect_expr_callees(hir, caller_mod, start, out);
            collect_expr_callees(hir, caller_mod, end, out);
        }
        HirExprKind::IntLit(_)
        | HirExprKind::FloatLit(_)
        | HirExprKind::BoolLit(_)
        | HirExprKind::StringLit(_)
        | HirExprKind::Ident(_)
        | HirExprKind::Path(_) => {}
    }
}

#[derive(Debug, Clone, Copy)]
struct Local {
    var: Variable,
    ty: ScalarTy,
    mutable: bool,
}

#[derive(Debug, Clone, Copy)]
struct TypedValue {
    value: Value,
    ty: ScalarTy,
}

struct FunctionLowerer<'a, M: Module> {
    builder: FunctionBuilder<'a>,
    module: &'a mut M,
    hir: &'a HirModule,
    fns: &'a BTreeMap<NodeId, DeclaredFn>,
    registry: &'a RuntimeRegistry,
    runtime_ids: &'a mut HashMap<&'static str, FuncId>,
    caller_mod: Option<&'a str>,
    ret: Option<ScalarTy>,
    scopes: Vec<HashMap<String, Local>>,
    func_refs: HashMap<FuncId, FuncRef>,
    terminated: bool,
}

impl<'a, M: Module> FunctionLowerer<'a, M> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        builder: FunctionBuilder<'a>,
        module: &'a mut M,
        hir: &'a HirModule,
        fns: &'a BTreeMap<NodeId, DeclaredFn>,
        registry: &'a RuntimeRegistry,
        runtime_ids: &'a mut HashMap<&'static str, FuncId>,
        caller_mod: Option<&'a str>,
        ret: Option<ScalarTy>,
    ) -> Self {
        Self {
            builder,
            module,
            hir,
            fns,
            registry,
            runtime_ids,
            caller_mod,
            ret,
            scopes: vec![HashMap::new()],
            func_refs: HashMap::new(),
            terminated: false,
        }
    }

    /// # EXTENSION POINT (Parte 2): ancho de puntero para punteros/slices
    ///
    /// Use este método al bajar tipos dependientes de la plataforma (`isize`, `usize`,
    /// punteros crudos y direcciones base/longitudes de slices).
    fn pointer_type(&self) -> Type {
        self.module.target_config().pointer_type()
    }

    fn lower_function(mut self, func: &HirFunction, sig: &FnSig) -> Result<(), CraneliftError> {
        let entry = self.builder.create_block();
        self.builder.append_block_params_for_function_params(entry);
        self.builder.switch_to_block(entry);
        self.terminated = false;

        let ptr_ty = self.pointer_type();
        let entry_params: Vec<Value> = self.builder.block_params(entry).to_vec();
        for (param, (&ty, val)) in func.params.iter().zip(sig.params.iter().zip(entry_params)) {
            let var = self.builder.declare_var(ty.clif_type(ptr_ty));
            self.builder.def_var(var, val);
            self.insert_local(
                param.name.clone(),
                Local {
                    var,
                    ty,
                    mutable: false,
                },
            );
        }

        self.lower_block(&func.body)?;

        if !self.terminated {
            if self.ret.is_none() {
                self.builder.ins().return_(&[]);
            } else {
                self.builder.ins().trap(TrapCode::unwrap_user(1));
            }
            self.terminated = true;
        }

        self.builder.seal_all_blocks();
        let cfg = self.module.target_config();
        self.builder.finalize(cfg);
        Ok(())
    }

    fn push_scope(&mut self) {
        self.scopes.push(HashMap::new());
    }

    fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    fn insert_local(&mut self, name: String, local: Local) {
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name, local);
        }
    }

    fn lookup_local(&self, name: &str) -> Option<Local> {
        for scope in self.scopes.iter().rev() {
            if let Some(local) = scope.get(name) {
                return Some(*local);
            }
        }
        None
    }

    fn ensure_reachable_block(&mut self) {
        if self.terminated {
            let dead = self.builder.create_block();
            self.builder.switch_to_block(dead);
            self.terminated = false;
        }
    }

    fn lower_block(&mut self, block: &HirBlock) -> Result<(), CraneliftError> {
        for stmt in &block.stmts {
            self.lower_stmt(stmt)?;
        }
        Ok(())
    }

    fn lower_stmt(&mut self, stmt: &HirStmt) -> Result<(), CraneliftError> {
        self.ensure_reachable_block();
        match &stmt.kind {
            HirStmtKind::Let {
                mutable,
                name,
                ty,
                value,
            } => {
                let target_ty = match ty {
                    Some(ty_expr) => resolve_type_expr(ty_expr, self.hir, self.caller_mod)?,
                    None => self.infer_type(value)?.unwrap_or(ScalarTy::I32),
                };
                let tv = self.lower_expr(value, Some(target_ty))?;
                let var = self
                    .builder
                    .declare_var(tv.ty.clif_type(self.pointer_type()));
                self.builder.def_var(var, tv.value);
                self.insert_local(
                    name.clone(),
                    Local {
                        var,
                        ty: tv.ty,
                        mutable: *mutable,
                    },
                );
            }
            HirStmtKind::Assign { target, value } => match &target.kind {
                HirExprKind::Ident(name) => {
                    let local = self.lookup_local(name).ok_or_else(|| {
                        CraneliftError::Type(format!("variable no declarada '{name}'"))
                    })?;
                    if !local.mutable {
                        return Err(CraneliftError::Type(format!(
                            "no se puede reasignar la variable inmutable '{name}'"
                        )));
                    }
                    let tv = self.lower_expr(value, Some(local.ty))?;
                    self.builder.def_var(local.var, tv.value);
                }
                HirExprKind::FieldAccess { .. } => {
                    return Err(CraneliftError::Unsupported(
                        "asignación a campos de struct/componente aún no soportada".to_string(),
                    ));
                }
                _ => {
                    return Err(CraneliftError::Unsupported(
                        "destino de asignación no soportado en backend Cranelift".to_string(),
                    ));
                }
            },
            HirStmtKind::If { .. }
            | HirStmtKind::While { .. }
            | HirStmtKind::For { .. }
            | HirStmtKind::ParallelFor { .. } => {
                self.lower_control_flow(stmt)?;
            }
            HirStmtKind::Return(Some(expr)) => {
                let expected = self.ret.ok_or_else(|| {
                    CraneliftError::Type(
                        "la función no declara valor de retorno pero ejecuta 'return <expr>'"
                            .to_string(),
                    )
                })?;
                let tv = self.lower_expr(expr, Some(expected))?;
                self.builder.ins().return_(&[tv.value]);
                self.terminated = true;
            }
            HirStmtKind::Return(None) => {
                if self.ret.is_some() {
                    return Err(CraneliftError::Type(
                        "la función declara valor de retorno pero ejecuta 'return;' vacío"
                            .to_string(),
                    ));
                }
                self.builder.ins().return_(&[]);
                self.terminated = true;
            }
            HirStmtKind::Expr(expr) => {
                if let HirExprKind::Call { callee, args } = &expr.kind {
                    let _ = self.lower_call(callee, args)?;
                } else {
                    let _ = self.lower_expr(expr, None)?;
                }
            }
        }
        Ok(())
    }

    /// # EXTENSION POINT (Parte 2): flujo de control (`while` / `for` / `parallel for`)
    ///
    /// Este método concentra el lowering de sentencias que introducen bloques básicos (CFG).
    /// Para añadir bucles `while` / `for` en la Parte 2:
    /// 1. Cree tres bloques: `header`, `body` y `exit`.
    /// 2. Emita `jump(header, &[])` desde el bloque actual y cambie a `header`.
    /// 3. En `header`, evalúe la condición como `bool` (`i8`) y emita
    ///    `brif(cond, body, &[], exit, &[])`.
    /// 4. En `body` (dentro de `push_scope`/`pop_scope`), baje el cuerpo del bucle y, si no
    ///    quedó terminado por un `return`/`break`, emita el back-edge `jump(header, &[])`.
    /// 5. Cambie a `exit` con `self.terminated = false`. `seal_all_blocks()` al final de
    ///    `lower_function` resuelve automáticamente los nodos phi (Variables SSA) del back-edge.
    /// 6. Para `break`/`continue`, mantenga una pila `Vec<LoopFrame { header, exit }>` en
    ///    `FunctionLowerer`.
    ///
    /// Véase `aot::define_c_entry_point` como ejemplo real de bucle `itoa` en Cranelift IR.
    fn lower_control_flow(&mut self, stmt: &HirStmt) -> Result<(), CraneliftError> {
        match &stmt.kind {
            HirStmtKind::If {
                condition,
                then_branch,
                else_branch,
            } => self.lower_if(condition, then_branch, else_branch.as_ref()),
            HirStmtKind::While { .. }
            | HirStmtKind::For { .. }
            | HirStmtKind::ParallelFor { .. } => Err(CraneliftError::Unsupported(
                "parallel for / bucles: pendiente Parte 2".to_string(),
            )),
            _ => Err(CraneliftError::Codegen(
                "lower_control_flow invocado sobre una sentencia no ramificante".to_string(),
            )),
        }
    }

    fn lower_if(
        &mut self,
        condition: &HirExpr,
        then_branch: &HirBlock,
        else_branch: Option<&HirBlock>,
    ) -> Result<(), CraneliftError> {
        let cond = self.lower_expr(condition, Some(ScalarTy::Bool))?;
        let then_blk = self.builder.create_block();
        let merge_blk = self.builder.create_block();
        let else_blk = else_branch.map(|_| self.builder.create_block());

        let false_target = else_blk.unwrap_or(merge_blk);
        self.builder
            .ins()
            .brif(cond.value, then_blk, &[], false_target, &[]);

        self.builder.switch_to_block(then_blk);
        self.terminated = false;
        self.push_scope();
        self.lower_block(then_branch)?;
        self.pop_scope();
        if !self.terminated {
            self.builder.ins().jump(merge_blk, &[]);
        }

        if let (Some(els), Some(els_blk)) = (else_branch, else_blk) {
            self.builder.switch_to_block(els_blk);
            self.terminated = false;
            self.push_scope();
            self.lower_block(els)?;
            self.pop_scope();
            if !self.terminated {
                self.builder.ins().jump(merge_blk, &[]);
            }
        }

        self.builder.switch_to_block(merge_blk);
        self.terminated = false;
        Ok(())
    }

    fn infer_type(&self, expr: &HirExpr) -> Result<Option<ScalarTy>, CraneliftError> {
        match &expr.kind {
            HirExprKind::IntLit(_) => Ok(None),
            HirExprKind::BoolLit(_) => Ok(Some(ScalarTy::Bool)),
            HirExprKind::Ident(name) => {
                let local = self.lookup_local(name).ok_or_else(|| {
                    CraneliftError::Type(format!("variable no declarada '{name}'"))
                })?;
                Ok(Some(local.ty))
            }
            HirExprKind::Unary {
                op: UnaryOp::Neg,
                expr: inner,
            } => self.infer_type(inner),
            HirExprKind::Unary {
                op: UnaryOp::Not, ..
            } => Ok(Some(ScalarTy::Bool)),
            HirExprKind::Binary { left, op, right } => match op {
                BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Mod => {
                    Ok(self.infer_type(left)?.or(self.infer_type(right)?))
                }
                BinaryOp::Eq
                | BinaryOp::Ne
                | BinaryOp::Lt
                | BinaryOp::Le
                | BinaryOp::Gt
                | BinaryOp::Ge
                | BinaryOp::And
                | BinaryOp::Or
                | BinaryOp::Implies => Ok(Some(ScalarTy::Bool)),
            },
            HirExprKind::Call { callee, args } => {
                if let Some(target_id) = resolve_callee(self.hir, self.caller_mod, callee) {
                    let decl = self.fns.get(&target_id).ok_or_else(|| {
                        CraneliftError::Unsupported(format!(
                            "llamada a '{target_id}' no incluida en el plan de compilación"
                        ))
                    })?;
                    return decl.sig.ret.map(Some).ok_or_else(|| {
                        CraneliftError::Type(format!(
                            "la función '{target_id}' no devuelve un valor"
                        ))
                    });
                }
                if let HirExprKind::Ident(name) = &callee.kind {
                    if (name == "max" || name == "min") && args.len() == 2 {
                        return Ok(self.infer_type(&args[0])?.or(self.infer_type(&args[1])?));
                    }
                    if name == "abs" && args.len() == 1 {
                        return self.infer_type(&args[0]);
                    }
                    if let Some(sym) = self.registry.get(name) {
                        return sym.ret.map(Some).ok_or_else(|| {
                            CraneliftError::Type(format!(
                                "la función de runtime '{name}' no devuelve un valor"
                            ))
                        });
                    }
                    return Err(CraneliftError::Unsupported(format!(
                        "función desconocida '{name}'"
                    )));
                }
                Err(CraneliftError::Unsupported(
                    "expresión de llamada no soportada en backend Cranelift".to_string(),
                ))
            }
            HirExprKind::FloatLit(_) => Err(CraneliftError::Unsupported(
                "literales flotantes aún no soportados en backend Cranelift".to_string(),
            )),
            HirExprKind::StringLit(_) => Err(CraneliftError::Unsupported(
                "literales string pendientes: Parte 2".to_string(),
            )),
            HirExprKind::Path(_) => Err(CraneliftError::Unsupported(
                "rutas de enum/módulo como valor aún no soportadas en backend Cranelift"
                    .to_string(),
            )),
            HirExprKind::FieldAccess { .. } => Err(CraneliftError::Unsupported(
                "acceso a campos de struct/componente aún no soportado en backend Cranelift"
                    .to_string(),
            )),
            HirExprKind::ArrayLit(_) | HirExprKind::Index { .. } | HirExprKind::Range { .. } => {
                Err(CraneliftError::Unsupported(
                    "arrays/rangos pendientes: Parte 2".to_string(),
                ))
            }
            HirExprKind::Quantifier { .. } => Err(CraneliftError::Unsupported(
                "cuantificadores lógicos solo están permitidos en contratos".to_string(),
            )),
        }
    }

    fn lower_expr(
        &mut self,
        expr: &HirExpr,
        expected: Option<ScalarTy>,
    ) -> Result<TypedValue, CraneliftError> {
        let tv = match &expr.kind {
            HirExprKind::IntLit(v) => {
                let ty = match expected {
                    Some(t) if t.is_integer() => t,
                    Some(t) => {
                        return Err(CraneliftError::Type(format!(
                            "literal entero incompatible con tipo esperado '{}'",
                            t.name()
                        )));
                    }
                    None => ScalarTy::I32,
                };
                let val = self.emit_int_const(*v, ty)?;
                TypedValue { value: val, ty }
            }
            HirExprKind::BoolLit(b) => {
                let bool_ty = ScalarTy::Bool.clif_type(self.pointer_type());
                let val = self.builder.ins().iconst(bool_ty, i64::from(*b));
                TypedValue {
                    value: val,
                    ty: ScalarTy::Bool,
                }
            }
            HirExprKind::Ident(name) => {
                let local = self.lookup_local(name).ok_or_else(|| {
                    CraneliftError::Type(format!("variable no declarada '{name}'"))
                })?;
                let val = self.builder.use_var(local.var);
                TypedValue {
                    value: val,
                    ty: local.ty,
                }
            }
            HirExprKind::Unary {
                op: UnaryOp::Neg,
                expr: inner,
            } => {
                if let HirExprKind::IntLit(v) = inner.kind {
                    let ty = match expected {
                        Some(t) if t.is_integer() => t,
                        Some(t) => {
                            return Err(CraneliftError::Type(format!(
                                "literal entero negativo incompatible con tipo esperado '{}'",
                                t.name()
                            )));
                        }
                        None => ScalarTy::I32,
                    };
                    if !ty.is_signed() {
                        return Err(CraneliftError::Type(format!(
                            "no se puede negar un entero sin signo '{}'",
                            ty.name()
                        )));
                    }
                    let neg_v = v.checked_neg().ok_or_else(|| {
                        CraneliftError::Type(format!("literal negativo fuera de rango: -{v}"))
                    })?;
                    let val = self.emit_int_const(neg_v, ty)?;
                    TypedValue { value: val, ty }
                } else {
                    let inner_tv = self.lower_expr(inner, expected)?;
                    if !inner_tv.ty.is_integer() || !inner_tv.ty.is_signed() {
                        return Err(CraneliftError::Type(format!(
                            "negación unaria no válida para tipo '{}'",
                            inner_tv.ty.name()
                        )));
                    }
                    let val = self.builder.ins().ineg(inner_tv.value);
                    TypedValue {
                        value: val,
                        ty: inner_tv.ty,
                    }
                }
            }
            HirExprKind::Unary {
                op: UnaryOp::Not,
                expr: inner,
            } => {
                let inner_tv = self.lower_expr(inner, Some(ScalarTy::Bool))?;
                let val = self.builder.ins().bxor_imm_u(inner_tv.value, 1);
                TypedValue {
                    value: val,
                    ty: ScalarTy::Bool,
                }
            }
            HirExprKind::Binary { left, op, right } => {
                self.lower_binary(left, *op, right, expected)?
            }
            HirExprKind::Call { callee, args } => {
                self.lower_call(callee, args)?.ok_or_else(|| {
                    CraneliftError::Type("la llamada no devuelve un valor utilizable".to_string())
                })?
            }
            HirExprKind::FloatLit(_) => {
                return Err(CraneliftError::Unsupported(
                    "literales flotantes aún no soportados en backend Cranelift".to_string(),
                ));
            }
            HirExprKind::StringLit(_) => {
                return Err(CraneliftError::Unsupported(
                    "literales string pendientes: Parte 2".to_string(),
                ));
            }
            HirExprKind::Path(_) => {
                return Err(CraneliftError::Unsupported(
                    "rutas de enum/módulo como valor aún no soportadas en backend Cranelift"
                        .to_string(),
                ));
            }
            HirExprKind::FieldAccess { .. } => {
                return Err(CraneliftError::Unsupported(
                    "acceso a campos de struct/componente aún no soportado en backend Cranelift"
                        .to_string(),
                ));
            }
            HirExprKind::ArrayLit(_) | HirExprKind::Index { .. } | HirExprKind::Range { .. } => {
                return Err(CraneliftError::Unsupported(
                    "arrays/rangos pendientes: Parte 2".to_string(),
                ));
            }
            HirExprKind::Quantifier { .. } => {
                return Err(CraneliftError::Unsupported(
                    "cuantificadores lógicos solo están permitidos en contratos".to_string(),
                ));
            }
        };

        if let Some(exp) = expected {
            if tv.ty != exp {
                return Err(CraneliftError::Type(format!(
                    "tipos incompatibles: esperado {}, encontrado {}",
                    exp.name(),
                    tv.ty.name()
                )));
            }
        }

        Ok(tv)
    }

    fn lower_binary(
        &mut self,
        left: &HirExpr,
        op: BinaryOp,
        right: &HirExpr,
        expected: Option<ScalarTy>,
    ) -> Result<TypedValue, CraneliftError> {
        match op {
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Mod => {
                let ty = self
                    .infer_type(left)?
                    .or(self.infer_type(right)?)
                    .or(expected)
                    .unwrap_or(ScalarTy::I32);
                if !ty.is_integer() {
                    return Err(CraneliftError::Type(format!(
                        "operador aritmético no válido para tipo '{}'",
                        ty.name()
                    )));
                }
                let l = self.lower_expr(left, Some(ty))?;
                let r = self.lower_expr(right, Some(ty))?;
                let val = match op {
                    BinaryOp::Add => self.builder.ins().iadd(l.value, r.value),
                    BinaryOp::Sub => self.builder.ins().isub(l.value, r.value),
                    BinaryOp::Mul => self.builder.ins().imul(l.value, r.value),
                    BinaryOp::Div if ty.is_signed() => self.builder.ins().sdiv(l.value, r.value),
                    BinaryOp::Div => self.builder.ins().udiv(l.value, r.value),
                    BinaryOp::Mod if ty.is_signed() => self.builder.ins().srem(l.value, r.value),
                    BinaryOp::Mod => self.builder.ins().urem(l.value, r.value),
                    _ => unreachable!(),
                };
                Ok(TypedValue { value: val, ty })
            }
            BinaryOp::Eq
            | BinaryOp::Ne
            | BinaryOp::Lt
            | BinaryOp::Le
            | BinaryOp::Gt
            | BinaryOp::Ge => {
                let operand_ty = self
                    .infer_type(left)?
                    .or(self.infer_type(right)?)
                    .unwrap_or(ScalarTy::I32);
                let l = self.lower_expr(left, Some(operand_ty))?;
                let r = self.lower_expr(right, Some(operand_ty))?;
                let signed = operand_ty.is_signed();
                let cc = match op {
                    BinaryOp::Eq => IntCC::Equal,
                    BinaryOp::Ne => IntCC::NotEqual,
                    BinaryOp::Lt if signed => IntCC::SignedLessThan,
                    BinaryOp::Lt => IntCC::UnsignedLessThan,
                    BinaryOp::Le if signed => IntCC::SignedLessThanOrEqual,
                    BinaryOp::Le => IntCC::UnsignedLessThanOrEqual,
                    BinaryOp::Gt if signed => IntCC::SignedGreaterThan,
                    BinaryOp::Gt => IntCC::UnsignedGreaterThan,
                    BinaryOp::Ge if signed => IntCC::SignedGreaterThanOrEqual,
                    BinaryOp::Ge => IntCC::UnsignedGreaterThanOrEqual,
                    _ => unreachable!(),
                };
                let val = self.builder.ins().icmp(cc, l.value, r.value);
                Ok(TypedValue {
                    value: val,
                    ty: ScalarTy::Bool,
                })
            }
            BinaryOp::And | BinaryOp::Or | BinaryOp::Implies => {
                self.lower_short_circuit(left, op, right)
            }
        }
    }

    fn lower_short_circuit(
        &mut self,
        left: &HirExpr,
        op: BinaryOp,
        right: &HirExpr,
    ) -> Result<TypedValue, CraneliftError> {
        let bool_ty = ScalarTy::Bool.clif_type(self.pointer_type());
        let l = self.lower_expr(left, Some(ScalarTy::Bool))?;
        let rhs_blk = self.builder.create_block();
        let merge_blk = self.builder.create_block();
        self.builder.append_block_param(merge_blk, bool_ty);

        match op {
            BinaryOp::And => {
                self.builder.ins().brif(
                    l.value,
                    rhs_blk,
                    &[],
                    merge_blk,
                    &[BlockArg::Value(l.value)],
                );
            }
            BinaryOp::Or => {
                self.builder.ins().brif(
                    l.value,
                    merge_blk,
                    &[BlockArg::Value(l.value)],
                    rhs_blk,
                    &[],
                );
            }
            BinaryOp::Implies => {
                let true_val = self.builder.ins().iconst(bool_ty, 1);
                self.builder.ins().brif(
                    l.value,
                    rhs_blk,
                    &[],
                    merge_blk,
                    &[BlockArg::Value(true_val)],
                );
            }
            _ => unreachable!(),
        }

        self.builder.switch_to_block(rhs_blk);
        self.terminated = false;
        let r = self.lower_expr(right, Some(ScalarTy::Bool))?;
        self.builder
            .ins()
            .jump(merge_blk, &[BlockArg::Value(r.value)]);

        self.builder.switch_to_block(merge_blk);
        self.terminated = false;
        let merged = self.builder.block_params(merge_blk)[0];
        Ok(TypedValue {
            value: merged,
            ty: ScalarTy::Bool,
        })
    }

    fn lower_call(
        &mut self,
        callee: &HirExpr,
        args: &[HirExpr],
    ) -> Result<Option<TypedValue>, CraneliftError> {
        // 1. Llamada a una función definida por el usuario en el HIR.
        if let Some(target_id) = resolve_callee(self.hir, self.caller_mod, callee) {
            let (func_id, sig) = {
                let decl = self.fns.get(&target_id).ok_or_else(|| {
                    CraneliftError::Unsupported(format!(
                        "llamada a '{target_id}' no incluida en el plan de compilación"
                    ))
                })?;
                (decl.func_id, decl.sig.clone())
            };

            if args.len() != sig.params.len() {
                return Err(CraneliftError::Type(format!(
                    "aridad incorrecta al llamar '{target_id}': esperados {}, recibidos {}",
                    sig.params.len(),
                    args.len()
                )));
            }

            let mut lowered_args = Vec::with_capacity(args.len());
            for (arg, param_ty) in args.iter().zip(&sig.params) {
                lowered_args.push(self.lower_expr(arg, Some(*param_ty))?.value);
            }

            let func_ref = self.func_ref_for(func_id);
            let call = self.builder.ins().call(func_ref, &lowered_args);
            return Ok(sig.ret.map(|ty| TypedValue {
                value: self.builder.inst_results(call)[0],
                ty,
            }));
        }

        // 2. Builtins aritméticos equivalentes al backend Rust (`max`, `min`, `abs`).
        if let HirExprKind::Ident(name) = &callee.kind {
            if (name == "max" || name == "min") && args.len() == 2 {
                let ty = self
                    .infer_type(&args[0])?
                    .or(self.infer_type(&args[1])?)
                    .unwrap_or(ScalarTy::I32);
                if !ty.is_integer() {
                    return Err(CraneliftError::Type(format!(
                        "builtin '{name}' requiere argumentos enteros, encontrado '{}'",
                        ty.name()
                    )));
                }
                let a = self.lower_expr(&args[0], Some(ty))?.value;
                let b = self.lower_expr(&args[1], Some(ty))?.value;
                let val = match (name.as_str(), ty.is_signed()) {
                    ("max", true) => self.builder.ins().smax(a, b),
                    ("max", false) => self.builder.ins().umax(a, b),
                    ("min", true) => self.builder.ins().smin(a, b),
                    ("min", false) => self.builder.ins().umin(a, b),
                    _ => unreachable!(),
                };
                return Ok(Some(TypedValue { value: val, ty }));
            }

            if name == "abs" && args.len() == 1 {
                let ty = self.infer_type(&args[0])?.unwrap_or(ScalarTy::I32);
                if !ty.is_integer() || !ty.is_signed() {
                    return Err(CraneliftError::Type(format!(
                        "builtin 'abs' requiere entero con signo, encontrado '{}'",
                        ty.name()
                    )));
                }
                let a = self.lower_expr(&args[0], Some(ty))?.value;
                let val = self.builder.ins().iabs(a);
                return Ok(Some(TypedValue { value: val, ty }));
            }

            // 3. Símbolos externos del runtime declarados de forma perezosa con `Linkage::Import`.
            if let Some(sym) = self.registry.get(name).cloned() {
                if args.len() != sym.params.len() {
                    return Err(CraneliftError::Type(format!(
                        "aridad incorrecta al llamar runtime '{name}': esperados {}, recibidos {}",
                        sym.params.len(),
                        args.len()
                    )));
                }
                let mut lowered_args = Vec::with_capacity(args.len());
                for (arg, param_ty) in args.iter().zip(&sym.params) {
                    lowered_args.push(self.lower_expr(arg, Some(*param_ty))?.value);
                }

                let func_id = if let Some(&cached) = self.runtime_ids.get(sym.name) {
                    cached
                } else {
                    let sig = runtime_signature(self.module, &sym);
                    let id = self
                        .module
                        .declare_function(sym.name, Linkage::Import, &sig)
                        .map_err(|e| CraneliftError::Codegen(format!("{e:?}")))?;
                    self.runtime_ids.insert(sym.name, id);
                    id
                };

                let func_ref = self.func_ref_for(func_id);
                let call = self.builder.ins().call(func_ref, &lowered_args);
                return Ok(sym.ret.map(|ty| TypedValue {
                    value: self.builder.inst_results(call)[0],
                    ty,
                }));
            }

            return Err(CraneliftError::Unsupported(format!(
                "función desconocida '{name}'"
            )));
        }

        Err(CraneliftError::Unsupported(
            "llamada no soportada en backend Cranelift".to_string(),
        ))
    }

    fn func_ref_for(&mut self, func_id: FuncId) -> FuncRef {
        if let Some(&cached) = self.func_refs.get(&func_id) {
            return cached;
        }
        let func_ref = self.module.declare_func_in_func(func_id, self.builder.func);
        self.func_refs.insert(func_id, func_ref);
        func_ref
    }

    fn emit_int_const(&mut self, value: i64, ty: ScalarTy) -> Result<Value, CraneliftError> {
        let ptr_ty = self.pointer_type();
        let bits = ty.bits(ptr_ty.bits());
        let in_range = if ty.is_signed() {
            if bits >= 64 {
                true
            } else {
                let min = -(1i64 << (bits - 1));
                let max = (1i64 << (bits - 1)) - 1;
                value >= min && value <= max
            }
        } else if value < 0 {
            false
        } else if bits >= 64 {
            true
        } else {
            let max = (1u64 << bits) - 1;
            (value as u64) <= max
        };

        if !in_range {
            return Err(CraneliftError::Type(format!(
                "literal entero {value} fuera de rango para '{}'",
                ty.name()
            )));
        }

        let imm = if bits < 64 {
            let mask = (1u64 << bits) - 1;
            ((value as u64) & mask) as i64
        } else {
            value
        };

        Ok(self.builder.ins().iconst(ty.clif_type(ptr_ty), imm))
    }
}
