//! Lowering HIR -> Cranelift IR (CLIF) compartido entre los backends JIT y AOT.

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

use blodus_ast::{AccessMode, BinaryOp, UnaryOp};
use blodus_hir::{
    resolve_callee, HirBlock, HirExpr, HirExprKind, HirFunction, HirModule, HirNodeKind, HirStmt,
    HirStmtKind, NodeId,
};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::types as clif_types;
use cranelift_codegen::ir::{
    AbiParam, Block, BlockArg, FuncRef, GlobalValue, InstBuilder, MemFlagsData, StackSlotData,
    StackSlotKind, TrapCode, Type, Value,
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Variable};
use cranelift_module::{DataDescription, DataId, FuncId, Linkage, Module};

use crate::error::CraneliftError;
use crate::runtime::{runtime_signature, RuntimeRegistry};
use crate::types::{resolve_type_expr, IrTy, ScalarTy};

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
    pub(crate) params: Vec<IrTy>,
    pub(crate) ret: Option<ScalarTy>,
}

#[derive(Debug, Clone)]
pub(crate) struct DeclaredFn {
    pub(crate) func_id: FuncId,
    pub(crate) sig: FnSig,
    pub(crate) symbol: String,
}

pub(crate) struct LoweredModule {
    pub(crate) declared: BTreeMap<NodeId, DeclaredFn>,
    pub(crate) runtime_ids: HashMap<&'static str, FuncId>,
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
    fn_linkage: Linkage,
    runtime_linkage: Linkage,
) -> Result<LoweredModule, CraneliftError> {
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
            ty.push_abi_params(ptr_ty, &mut clif_sig.params);
            params.push(ty);
        }
        let ret = match &func.return_type {
            Some(ret_ty) => {
                let ty = resolve_type_expr(ret_ty, hir, caller_mod)?;
                let Some(scalar) = ty.as_scalar() else {
                    return Err(CraneliftError::Unsupported(format!(
                        "devolver tipo '{}' desde una función no está soportado en backend Cranelift",
                        ty.name()
                    )));
                };
                clif_sig
                    .returns
                    .push(AbiParam::new(scalar.clif_type(ptr_ty)));
                Some(scalar)
            }
            None => None,
        };

        let symbol = symbol_name(id);
        let func_id = module
            .declare_function(&symbol, fn_linkage, &clif_sig)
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
    let mut string_data: HashMap<String, DataId> = HashMap::new();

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
                runtime_linkage,
                &mut string_data,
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

    Ok(LoweredModule {
        declared,
        runtime_ids,
    })
}

fn build_clif_signature<M: Module>(module: &M, sig: &FnSig) -> cranelift_codegen::ir::Signature {
    let ptr_ty = module.target_config().pointer_type();
    let mut clif_sig = module.make_signature();
    for p in &sig.params {
        p.push_abi_params(ptr_ty, &mut clif_sig.params);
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
enum LocalStorage {
    Scalar(Variable),
    Fat { ptr: Variable, len: Variable },
}

#[derive(Debug, Clone, Copy)]
struct Local {
    storage: LocalStorage,
    ty: IrTy,
    mutable: bool,
    slice_writable: bool,
}

#[derive(Debug, Clone, Copy)]
enum IrValue {
    Scalar(Value),
    Fat { ptr: Value, len: Value },
}

impl IrValue {
    fn expect_scalar(self, context: &str) -> Result<Value, CraneliftError> {
        match self {
            Self::Scalar(v) => Ok(v),
            Self::Fat { .. } => Err(CraneliftError::Type(format!(
                "se esperaba un valor escalar en {context}"
            ))),
        }
    }

    fn expect_fat(self, context: &str) -> Result<(Value, Value), CraneliftError> {
        match self {
            Self::Fat { ptr, len } => Ok((ptr, len)),
            Self::Scalar(_) => Err(CraneliftError::Type(format!(
                "se esperaba un slice/str en {context}"
            ))),
        }
    }

    fn push_abi_values(self, out: &mut Vec<Value>) {
        match self {
            Self::Scalar(v) => out.push(v),
            Self::Fat { ptr, len } => {
                out.push(ptr);
                out.push(len);
            }
        }
    }
}

#[derive(Debug, Clone, Copy)]
struct TypedValue {
    value: IrValue,
    ty: IrTy,
}

#[derive(Debug, Clone, Copy)]
struct LoopFrame {
    #[allow(dead_code)]
    header: Block,
    #[allow(dead_code)]
    exit: Block,
}

struct FunctionLowerer<'a, M: Module> {
    builder: FunctionBuilder<'a>,
    module: &'a mut M,
    hir: &'a HirModule,
    fns: &'a BTreeMap<NodeId, DeclaredFn>,
    registry: &'a RuntimeRegistry,
    runtime_ids: &'a mut HashMap<&'static str, FuncId>,
    runtime_linkage: Linkage,
    string_data: &'a mut HashMap<String, DataId>,
    caller_mod: Option<&'a str>,
    ret: Option<ScalarTy>,
    scopes: Vec<HashMap<String, Local>>,
    loop_stack: Vec<LoopFrame>,
    func_refs: HashMap<FuncId, FuncRef>,
    data_refs: HashMap<DataId, GlobalValue>,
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
        runtime_linkage: Linkage,
        string_data: &'a mut HashMap<String, DataId>,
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
            runtime_linkage,
            string_data,
            caller_mod,
            ret,
            scopes: vec![HashMap::new()],
            loop_stack: Vec::new(),
            func_refs: HashMap::new(),
            data_refs: HashMap::new(),
            terminated: false,
        }
    }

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
        let mut param_idx = 0usize;
        for (param, &ty) in func.params.iter().zip(sig.params.iter()) {
            let storage = match ty {
                IrTy::Scalar(scalar) => {
                    let val = entry_params[param_idx];
                    param_idx += 1;
                    let var = self.builder.declare_var(scalar.clif_type(ptr_ty));
                    self.builder.def_var(var, val);
                    LocalStorage::Scalar(var)
                }
                IrTy::Str | IrTy::Slice(_) => {
                    let ptr_val = entry_params[param_idx];
                    let len_val = entry_params[param_idx + 1];
                    param_idx += 2;
                    let ptr_var = self.builder.declare_var(ptr_ty);
                    let len_var = self.builder.declare_var(clif_types::I64);
                    self.builder.def_var(ptr_var, ptr_val);
                    self.builder.def_var(len_var, len_val);
                    LocalStorage::Fat {
                        ptr: ptr_var,
                        len: len_var,
                    }
                }
            };
            self.insert_local(
                param.name.clone(),
                Local {
                    storage,
                    ty,
                    mutable: false,
                    slice_writable: param.ty.access == Some(AccessMode::Write),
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
        for (idx, stmt) in block.stmts.iter().enumerate() {
            self.lower_stmt(stmt, &block.stmts[idx + 1..])?;
        }
        Ok(())
    }

    fn lower_stmt(&mut self, stmt: &HirStmt, remaining: &[HirStmt]) -> Result<(), CraneliftError> {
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
                    None => match self.infer_type(value)? {
                        Some(inferred) => inferred,
                        None => IrTy::Scalar(
                            self.infer_local_hint(name, remaining)
                                .unwrap_or(ScalarTy::I32),
                        ),
                    },
                };
                let tv = self.lower_expr(value, Some(target_ty))?;
                let ptr_ty = self.pointer_type();
                let storage = match tv.value {
                    IrValue::Scalar(v) => {
                        let clif_ty = tv
                            .ty
                            .as_scalar()
                            .expect("scalar value has scalar type")
                            .clif_type(ptr_ty);
                        let var = self.builder.declare_var(clif_ty);
                        self.builder.def_var(var, v);
                        LocalStorage::Scalar(var)
                    }
                    IrValue::Fat { ptr, len } => {
                        let ptr_var = self.builder.declare_var(ptr_ty);
                        let len_var = self.builder.declare_var(clif_types::I64);
                        self.builder.def_var(ptr_var, ptr);
                        self.builder.def_var(len_var, len);
                        LocalStorage::Fat {
                            ptr: ptr_var,
                            len: len_var,
                        }
                    }
                };
                let slice_writable = *mutable
                    || ty
                        .as_ref()
                        .is_some_and(|t| t.access == Some(AccessMode::Write));
                self.insert_local(
                    name.clone(),
                    Local {
                        storage,
                        ty: tv.ty,
                        mutable: *mutable,
                        slice_writable,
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
                    match (local.storage, tv.value) {
                        (LocalStorage::Scalar(var), IrValue::Scalar(v)) => {
                            self.builder.def_var(var, v);
                        }
                        (
                            LocalStorage::Fat {
                                ptr: ptr_var,
                                len: len_var,
                            },
                            IrValue::Fat { ptr, len },
                        ) => {
                            self.builder.def_var(ptr_var, ptr);
                            self.builder.def_var(len_var, len);
                        }
                        _ => {
                            return Err(CraneliftError::Type(format!(
                                "asignación incompatible para '{name}'"
                            )));
                        }
                    }
                }
                HirExprKind::Index { object, index } => {
                    if let HirExprKind::Ident(arr_name) = &object.kind {
                        let local = self.lookup_local(arr_name).ok_or_else(|| {
                            CraneliftError::Type(format!("variable no declarada '{arr_name}'"))
                        })?;
                        if !local.mutable && !local.slice_writable {
                            return Err(CraneliftError::Type(format!(
                                "no se puede escribir en el slice inmutable '{arr_name}'"
                            )));
                        }
                    } else {
                        return Err(CraneliftError::Type(
                            "solo se puede indexar para escritura sobre un slice con nombre"
                                .to_string(),
                        ));
                    }

                    let obj_tv = self.lower_expr(object, None)?;
                    let IrTy::Slice(elem_ty) = obj_tv.ty else {
                        return Err(CraneliftError::Type(format!(
                            "la indexación de escritura requiere un slice [T], encontrado '{}'",
                            obj_tv.ty.name()
                        )));
                    };
                    let (ptr, len) = obj_tv.value.expect_fat("asignación indexada")?;
                    let idx_i64 = self.lower_index_as_i64(index)?;
                    let val_tv = self.lower_expr(value, Some(IrTy::Scalar(elem_ty)))?;
                    let val_scalar = val_tv.value.expect_scalar("asignación indexada")?;
                    let elem_addr = self.emit_checked_elem_addr(ptr, len, idx_i64, elem_ty)?;
                    self.builder
                        .ins()
                        .store(MemFlagsData::trusted(), val_scalar, elem_addr, 0);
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
                let tv = self.lower_expr(expr, Some(IrTy::Scalar(expected)))?;
                let val = tv.value.expect_scalar("return")?;
                self.builder.ins().return_(&[val]);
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
                    let _ = self.lower_call(callee, args, None)?;
                } else {
                    let _ = self.lower_expr(expr, None)?;
                }
            }
        }
        Ok(())
    }

    fn lower_control_flow(&mut self, stmt: &HirStmt) -> Result<(), CraneliftError> {
        match &stmt.kind {
            HirStmtKind::If {
                condition,
                then_branch,
                else_branch,
            } => self.lower_if(condition, then_branch, else_branch.as_ref()),
            HirStmtKind::While {
                condition, body, ..
            } => self.lower_while(condition, body),
            HirStmtKind::For {
                binding,
                start,
                end,
                body,
                ..
            } => self.lower_for(binding, start, end, body),
            HirStmtKind::ParallelFor { .. } => Err(CraneliftError::Unsupported(
                "parallel for aún no soportado en backend Cranelift".to_string(),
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
        let cond = self.lower_expr(condition, Some(IrTy::Scalar(ScalarTy::Bool)))?;
        let cond_val = cond.value.expect_scalar("condición if")?;
        let then_blk = self.builder.create_block();
        let merge_blk = self.builder.create_block();
        let else_blk = else_branch.map(|_| self.builder.create_block());

        let false_target = else_blk.unwrap_or(merge_blk);
        self.builder
            .ins()
            .brif(cond_val, then_blk, &[], false_target, &[]);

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

    fn lower_while(&mut self, condition: &HirExpr, body: &HirBlock) -> Result<(), CraneliftError> {
        let header = self.builder.create_block();
        let body_blk = self.builder.create_block();
        let exit = self.builder.create_block();

        self.builder.ins().jump(header, &[]);

        self.builder.switch_to_block(header);
        self.terminated = false;
        let cond = self.lower_expr(condition, Some(IrTy::Scalar(ScalarTy::Bool)))?;
        let cond_val = cond.value.expect_scalar("condición while")?;
        self.builder.ins().brif(cond_val, body_blk, &[], exit, &[]);

        self.builder.switch_to_block(body_blk);
        self.terminated = false;
        self.loop_stack.push(LoopFrame { header, exit });
        self.push_scope();
        self.lower_block(body)?;
        self.pop_scope();
        self.loop_stack.pop();
        if !self.terminated {
            self.builder.ins().jump(header, &[]);
        }

        self.builder.switch_to_block(exit);
        self.terminated = false;
        Ok(())
    }

    fn lower_for(
        &mut self,
        binding: &str,
        start: &HirExpr,
        end: &HirExpr,
        body: &HirBlock,
    ) -> Result<(), CraneliftError> {
        let start_ty = self.infer_type(start)?.and_then(IrTy::as_scalar);
        let end_ty = self.infer_type(end)?.and_then(IrTy::as_scalar);
        let loop_ty = start_ty
            .or(end_ty)
            .or_else(|| self.infer_local_hint(binding, &body.stmts))
            .unwrap_or(ScalarTy::I64);
        if !loop_ty.is_integer() {
            return Err(CraneliftError::Type(format!(
                "el rango de bucle 'for' requiere tipo entero, encontrado '{}'",
                loop_ty.name()
            )));
        }

        let start_val = self
            .lower_expr(start, Some(IrTy::Scalar(loop_ty)))?
            .value
            .expect_scalar("inicio de rango for")?;
        let end_val = self
            .lower_expr(end, Some(IrTy::Scalar(loop_ty)))?
            .value
            .expect_scalar("fin de rango for")?;

        let ptr_ty = self.pointer_type();
        let idx_var = self.builder.declare_var(loop_ty.clif_type(ptr_ty));
        self.builder.def_var(idx_var, start_val);

        let header = self.builder.create_block();
        let body_blk = self.builder.create_block();
        let exit = self.builder.create_block();

        self.builder.ins().jump(header, &[]);

        self.builder.switch_to_block(header);
        self.terminated = false;
        let cur_idx = self.builder.use_var(idx_var);
        let cc = if loop_ty.is_signed() {
            IntCC::SignedLessThan
        } else {
            IntCC::UnsignedLessThan
        };
        let cond = self.builder.ins().icmp(cc, cur_idx, end_val);
        self.builder.ins().brif(cond, body_blk, &[], exit, &[]);

        self.builder.switch_to_block(body_blk);
        self.terminated = false;
        self.loop_stack.push(LoopFrame { header, exit });
        self.push_scope();
        self.insert_local(
            binding.to_string(),
            Local {
                storage: LocalStorage::Scalar(idx_var),
                ty: IrTy::Scalar(loop_ty),
                mutable: false,
                slice_writable: false,
            },
        );
        self.lower_block(body)?;
        self.pop_scope();
        self.loop_stack.pop();

        if !self.terminated {
            let cur = self.builder.use_var(idx_var);
            let one = self.emit_int_const(1, loop_ty)?;
            let next = self.builder.ins().iadd(cur, one);
            self.builder.def_var(idx_var, next);
            self.builder.ins().jump(header, &[]);
        }

        self.builder.switch_to_block(exit);
        self.terminated = false;
        Ok(())
    }

    fn infer_local_hint(&self, var_name: &str, stmts: &[HirStmt]) -> Option<ScalarTy> {
        for stmt in stmts {
            match &stmt.kind {
                HirStmtKind::Let { name, value, .. } => {
                    if let Some(h) = self.hint_from_expr(var_name, value) {
                        return Some(h);
                    }
                    if name == var_name {
                        return None;
                    }
                }
                HirStmtKind::Assign { target, value } => {
                    if let HirExprKind::Ident(name) = &target.kind {
                        if name == var_name {
                            if let Ok(Some(IrTy::Scalar(s))) = self.infer_type(value) {
                                if s.is_integer() {
                                    return Some(s);
                                }
                            }
                            if let Some(h) = self.hint_from_expr(var_name, value) {
                                return Some(h);
                            }
                        }
                    }
                    if let Some(h) = self
                        .hint_from_expr(var_name, target)
                        .or_else(|| self.hint_from_expr(var_name, value))
                    {
                        return Some(h);
                    }
                }
                HirStmtKind::If {
                    condition,
                    then_branch,
                    else_branch,
                } => {
                    if let Some(h) = self
                        .hint_from_expr(var_name, condition)
                        .or_else(|| self.infer_local_hint(var_name, &then_branch.stmts))
                        .or_else(|| {
                            else_branch
                                .as_ref()
                                .and_then(|b| self.infer_local_hint(var_name, &b.stmts))
                        })
                    {
                        return Some(h);
                    }
                }
                HirStmtKind::While {
                    condition, body, ..
                } => {
                    if let Some(h) = self
                        .hint_from_expr(var_name, condition)
                        .or_else(|| self.infer_local_hint(var_name, &body.stmts))
                    {
                        return Some(h);
                    }
                }
                HirStmtKind::For {
                    binding,
                    start,
                    end,
                    body,
                    ..
                } => {
                    if let Some(h) = self
                        .hint_from_expr(var_name, start)
                        .or_else(|| self.hint_from_expr(var_name, end))
                    {
                        return Some(h);
                    }
                    if binding != var_name {
                        if let Some(h) = self.infer_local_hint(var_name, &body.stmts) {
                            return Some(h);
                        }
                    }
                }
                HirStmtKind::ParallelFor { .. } => {}
                HirStmtKind::Return(Some(expr)) => {
                    if expr_mentions_ident(expr, var_name) {
                        if let Some(ret) = self.ret.filter(|s| s.is_integer()) {
                            return Some(ret);
                        }
                    }
                    if let Some(h) = self.hint_from_expr(var_name, expr) {
                        return Some(h);
                    }
                }
                HirStmtKind::Return(None) => {}
                HirStmtKind::Expr(expr) => {
                    if let Some(h) = self.hint_from_expr(var_name, expr) {
                        return Some(h);
                    }
                }
            }
        }
        None
    }

    fn hint_from_expr(&self, var_name: &str, expr: &HirExpr) -> Option<ScalarTy> {
        match &expr.kind {
            HirExprKind::Binary { left, right, .. } => {
                if expr_mentions_ident(left, var_name) {
                    if let Ok(Some(IrTy::Scalar(s))) = self.infer_type(right) {
                        if s.is_integer() {
                            return Some(s);
                        }
                    }
                }
                if expr_mentions_ident(right, var_name) {
                    if let Ok(Some(IrTy::Scalar(s))) = self.infer_type(left) {
                        if s.is_integer() {
                            return Some(s);
                        }
                    }
                }
                self.hint_from_expr(var_name, left)
                    .or_else(|| self.hint_from_expr(var_name, right))
            }
            HirExprKind::Unary { expr: inner, .. } => self.hint_from_expr(var_name, inner),
            HirExprKind::Index { object, index } => {
                if expr_mentions_ident(index, var_name) {
                    return Some(ScalarTy::I64);
                }
                self.hint_from_expr(var_name, object)
                    .or_else(|| self.hint_from_expr(var_name, index))
            }
            HirExprKind::Call { callee, args } => {
                if let Some(target_id) = resolve_callee(self.hir, self.caller_mod, callee) {
                    if let Some(decl) = self.fns.get(&target_id) {
                        for (arg, param_ty) in args.iter().zip(&decl.sig.params) {
                            if expr_mentions_ident(arg, var_name) {
                                if let Some(s) = param_ty.as_scalar().filter(|s| s.is_integer()) {
                                    return Some(s);
                                }
                            }
                        }
                    }
                }
                for arg in args {
                    if let Some(h) = self.hint_from_expr(var_name, arg) {
                        return Some(h);
                    }
                }
                None
            }
            HirExprKind::ArrayLit(elems) => {
                for elem in elems {
                    if let Some(h) = self.hint_from_expr(var_name, elem) {
                        return Some(h);
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn infer_type(&self, expr: &HirExpr) -> Result<Option<IrTy>, CraneliftError> {
        match &expr.kind {
            HirExprKind::IntLit(_) => Ok(None),
            HirExprKind::BoolLit(_) => Ok(Some(IrTy::Scalar(ScalarTy::Bool))),
            HirExprKind::StringLit(_) => Ok(Some(IrTy::Str)),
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
            } => Ok(Some(IrTy::Scalar(ScalarTy::Bool))),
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
                | BinaryOp::Implies => Ok(Some(IrTy::Scalar(ScalarTy::Bool))),
            },
            HirExprKind::ArrayLit(elems) => {
                if elems.is_empty() {
                    return Ok(None);
                }
                for elem in elems {
                    if let Some(ty) = self.infer_type(elem)? {
                        let Some(scalar) = ty.as_scalar() else {
                            return Err(CraneliftError::Unsupported(format!(
                                "elementos de array de tipo '{}' aún no soportados en backend Cranelift",
                                ty.name()
                            )));
                        };
                        return Ok(Some(IrTy::Slice(scalar)));
                    }
                }
                Ok(Some(IrTy::Slice(ScalarTy::I64)))
            }
            HirExprKind::Index { object, .. } => {
                let obj_ty = self.infer_type(object)?.ok_or_else(|| {
                    CraneliftError::Type(
                        "no se pudo inferir el tipo del array indexado".to_string(),
                    )
                })?;
                match obj_ty {
                    IrTy::Slice(elem) => Ok(Some(IrTy::Scalar(elem))),
                    other => Err(CraneliftError::Type(format!(
                        "la indexación requiere un slice [T], encontrado '{}'",
                        other.name()
                    ))),
                }
            }
            HirExprKind::Call { callee, args } => {
                if let Some(target_id) = resolve_callee(self.hir, self.caller_mod, callee) {
                    let decl = self.fns.get(&target_id).ok_or_else(|| {
                        CraneliftError::Unsupported(format!(
                            "llamada a '{target_id}' no incluida en el plan de compilación"
                        ))
                    })?;
                    return decl.sig.ret.map(|s| Some(IrTy::Scalar(s))).ok_or_else(|| {
                        CraneliftError::Type(format!(
                            "la función '{target_id}' no devuelve un valor"
                        ))
                    });
                }
                if let HirExprKind::Ident(name) = &callee.kind {
                    if name == "len" && args.len() == 1 {
                        return Ok(Some(IrTy::Scalar(ScalarTy::I64)));
                    }
                    if (name == "max" || name == "min") && args.len() == 2 {
                        return Ok(self.infer_type(&args[0])?.or(self.infer_type(&args[1])?));
                    }
                    if name == "abs" && args.len() == 1 {
                        return self.infer_type(&args[0]);
                    }
                    if let Some(sym) = self.registry.get(name) {
                        return sym.ret.map(|s| Some(IrTy::Scalar(s))).ok_or_else(|| {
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
            HirExprKind::Path(_) => Err(CraneliftError::Unsupported(
                "rutas de enum/módulo como valor aún no soportadas en backend Cranelift"
                    .to_string(),
            )),
            HirExprKind::FieldAccess { .. } => Err(CraneliftError::Unsupported(
                "acceso a campos de struct/componente aún no soportado en backend Cranelift"
                    .to_string(),
            )),
            HirExprKind::Range { .. } => Err(CraneliftError::Unsupported(
                "rangos como expresión independiente no están soportados en backend Cranelift"
                    .to_string(),
            )),
            HirExprKind::Quantifier { .. } => Err(CraneliftError::Unsupported(
                "cuantificadores lógicos solo están permitidos en contratos".to_string(),
            )),
        }
    }

    fn lower_expr(
        &mut self,
        expr: &HirExpr,
        expected: Option<IrTy>,
    ) -> Result<TypedValue, CraneliftError> {
        let tv = match &expr.kind {
            HirExprKind::IntLit(v) => {
                let ty = match expected {
                    Some(IrTy::Scalar(t)) if t.is_integer() => t,
                    Some(other) => {
                        return Err(CraneliftError::Type(format!(
                            "literal entero incompatible con tipo esperado '{}'",
                            other.name()
                        )));
                    }
                    None => ScalarTy::I32,
                };
                let val = self.emit_int_const(*v, ty)?;
                TypedValue {
                    value: IrValue::Scalar(val),
                    ty: IrTy::Scalar(ty),
                }
            }
            HirExprKind::BoolLit(b) => {
                let bool_ty = ScalarTy::Bool.clif_type(self.pointer_type());
                let val = self.builder.ins().iconst(bool_ty, i64::from(*b));
                TypedValue {
                    value: IrValue::Scalar(val),
                    ty: IrTy::Scalar(ScalarTy::Bool),
                }
            }
            HirExprKind::StringLit(s) => {
                let (ptr, len) = self.emit_string_literal(s)?;
                TypedValue {
                    value: IrValue::Fat { ptr, len },
                    ty: IrTy::Str,
                }
            }
            HirExprKind::Ident(name) => {
                let local = self.lookup_local(name).ok_or_else(|| {
                    CraneliftError::Type(format!("variable no declarada '{name}'"))
                })?;
                let value = match local.storage {
                    LocalStorage::Scalar(var) => IrValue::Scalar(self.builder.use_var(var)),
                    LocalStorage::Fat { ptr, len } => IrValue::Fat {
                        ptr: self.builder.use_var(ptr),
                        len: self.builder.use_var(len),
                    },
                };
                TypedValue {
                    value,
                    ty: local.ty,
                }
            }
            HirExprKind::Unary {
                op: UnaryOp::Neg,
                expr: inner,
            } => {
                if let HirExprKind::IntLit(v) = inner.kind {
                    let ty = match expected {
                        Some(IrTy::Scalar(t)) if t.is_integer() => t,
                        Some(other) => {
                            return Err(CraneliftError::Type(format!(
                                "literal entero negativo incompatible con tipo esperado '{}'",
                                other.name()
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
                    TypedValue {
                        value: IrValue::Scalar(val),
                        ty: IrTy::Scalar(ty),
                    }
                } else {
                    let inner_tv = self.lower_expr(inner, expected)?;
                    let Some(inner_scalar) = inner_tv.ty.as_scalar() else {
                        return Err(CraneliftError::Type(format!(
                            "negación unaria no válida para tipo '{}'",
                            inner_tv.ty.name()
                        )));
                    };
                    if !inner_scalar.is_integer() || !inner_scalar.is_signed() {
                        return Err(CraneliftError::Type(format!(
                            "negación unaria no válida para tipo '{}'",
                            inner_scalar.name()
                        )));
                    }
                    let inner_val = inner_tv.value.expect_scalar("negación unaria")?;
                    let val = self.builder.ins().ineg(inner_val);
                    TypedValue {
                        value: IrValue::Scalar(val),
                        ty: IrTy::Scalar(inner_scalar),
                    }
                }
            }
            HirExprKind::Unary {
                op: UnaryOp::Not,
                expr: inner,
            } => {
                let inner_tv = self.lower_expr(inner, Some(IrTy::Scalar(ScalarTy::Bool)))?;
                let inner_val = inner_tv.value.expect_scalar("operador !")?;
                let val = self.builder.ins().bxor_imm_u(inner_val, 1);
                TypedValue {
                    value: IrValue::Scalar(val),
                    ty: IrTy::Scalar(ScalarTy::Bool),
                }
            }
            HirExprKind::Binary { left, op, right } => {
                self.lower_binary(left, *op, right, expected)?
            }
            HirExprKind::ArrayLit(elems) => self.lower_array_lit(elems, expected)?,
            HirExprKind::Index { object, index } => self.lower_index(object, index)?,
            HirExprKind::Call { callee, args } => {
                self.lower_call(callee, args, expected)?.ok_or_else(|| {
                    CraneliftError::Type("la llamada no devuelve un valor utilizable".to_string())
                })?
            }
            HirExprKind::FloatLit(_) => {
                return Err(CraneliftError::Unsupported(
                    "literales flotantes aún no soportados en backend Cranelift".to_string(),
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
            HirExprKind::Range { .. } => {
                return Err(CraneliftError::Unsupported(
                    "rangos como expresión independiente no están soportados en backend Cranelift"
                        .to_string(),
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

    fn emit_string_literal(&mut self, s: &str) -> Result<(Value, Value), CraneliftError> {
        let data_id = if let Some(&existing) = self.string_data.get(s) {
            existing
        } else {
            let sym_name = format!("__blodus_str_{}", self.string_data.len());
            let id = self
                .module
                .declare_data(&sym_name, Linkage::Local, false, false)
                .map_err(|e| CraneliftError::Codegen(format!("{e:?}")))?;
            let mut desc = DataDescription::new();
            let mut bytes = s.as_bytes().to_vec();
            bytes.push(0);
            desc.define(bytes.into_boxed_slice());
            self.module
                .define_data(id, &desc)
                .map_err(|e| CraneliftError::Codegen(format!("{e:?}")))?;
            self.string_data.insert(s.to_string(), id);
            id
        };

        let gv = self.data_ref_for(data_id);
        let ptr_ty = self.pointer_type();
        let ptr = self.builder.ins().symbol_value(ptr_ty, gv);
        let len = self.builder.ins().iconst(clif_types::I64, s.len() as i64);
        Ok((ptr, len))
    }

    fn lower_array_lit(
        &mut self,
        elems: &[HirExpr],
        expected: Option<IrTy>,
    ) -> Result<TypedValue, CraneliftError> {
        let elem_ty = match expected {
            Some(IrTy::Slice(t)) => t,
            Some(other) => {
                return Err(CraneliftError::Type(format!(
                    "literal array incompatible con tipo esperado '{}'",
                    other.name()
                )));
            }
            None => {
                if elems.is_empty() {
                    return Err(CraneliftError::Type(
                        "no se puede inferir el tipo de un array literal vacío sin anotación"
                            .to_string(),
                    ));
                }
                let mut inferred = None;
                for elem in elems {
                    if let Some(ty) = self.infer_type(elem)? {
                        let Some(scalar) = ty.as_scalar() else {
                            return Err(CraneliftError::Unsupported(format!(
                                "elementos de array de tipo '{}' aún no soportados en backend Cranelift",
                                ty.name()
                            )));
                        };
                        inferred = Some(scalar);
                        break;
                    }
                }
                inferred.unwrap_or(ScalarTy::I64)
            }
        };

        let ptr_ty = self.pointer_type();
        let clif_elem_ty = elem_ty.clif_type(ptr_ty);
        let elem_bytes = clif_elem_ty.bytes();
        let align_shift = elem_bytes.trailing_zeros() as u8;

        if elems.is_empty() {
            let slot = self.builder.create_sized_stack_slot(StackSlotData::new(
                StackSlotKind::ExplicitSlot,
                elem_bytes,
                align_shift,
            ));
            let base_ptr = self.builder.ins().stack_addr(ptr_ty, slot, 0);
            let zero_len = self.builder.ins().iconst(clif_types::I64, 0);
            return Ok(TypedValue {
                value: IrValue::Fat {
                    ptr: base_ptr,
                    len: zero_len,
                },
                ty: IrTy::Slice(elem_ty),
            });
        }

        let total_bytes = elem_bytes
            .checked_mul(elems.len() as u32)
            .ok_or_else(|| CraneliftError::Codegen("desbordamiento de tamaño de array".into()))?;
        let slot = self.builder.create_sized_stack_slot(StackSlotData::new(
            StackSlotKind::ExplicitSlot,
            total_bytes,
            align_shift,
        ));
        let base_ptr = self.builder.ins().stack_addr(ptr_ty, slot, 0);
        let trusted = MemFlagsData::trusted();

        for (idx, elem) in elems.iter().enumerate() {
            let tv = self.lower_expr(elem, Some(IrTy::Scalar(elem_ty)))?;
            let val = tv.value.expect_scalar("elemento de array")?;
            let offset = (idx as i32) * (elem_bytes as i32);
            self.builder.ins().store(trusted, val, base_ptr, offset);
        }

        let len_val = self
            .builder
            .ins()
            .iconst(clif_types::I64, elems.len() as i64);
        Ok(TypedValue {
            value: IrValue::Fat {
                ptr: base_ptr,
                len: len_val,
            },
            ty: IrTy::Slice(elem_ty),
        })
    }

    fn lower_index(
        &mut self,
        object: &HirExpr,
        index: &HirExpr,
    ) -> Result<TypedValue, CraneliftError> {
        let obj_tv = self.lower_expr(object, None)?;
        let IrTy::Slice(elem_ty) = obj_tv.ty else {
            return Err(CraneliftError::Type(format!(
                "la indexación requiere un slice [T], encontrado '{}'",
                obj_tv.ty.name()
            )));
        };
        let (ptr, len) = obj_tv.value.expect_fat("indexación")?;
        let idx_i64 = self.lower_index_as_i64(index)?;
        let elem_addr = self.emit_checked_elem_addr(ptr, len, idx_i64, elem_ty)?;
        let clif_elem_ty = elem_ty.clif_type(self.pointer_type());
        let val = self
            .builder
            .ins()
            .load(clif_elem_ty, MemFlagsData::trusted(), elem_addr, 0);
        Ok(TypedValue {
            value: IrValue::Scalar(val),
            ty: IrTy::Scalar(elem_ty),
        })
    }

    fn lower_index_as_i64(&mut self, index: &HirExpr) -> Result<Value, CraneliftError> {
        let idx_ty = match self.infer_type(index)? {
            Some(IrTy::Scalar(s)) if s.is_integer() => s,
            Some(other) => {
                return Err(CraneliftError::Type(format!(
                    "el índice de array debe ser entero, encontrado '{}'",
                    other.name()
                )));
            }
            None => ScalarTy::I64,
        };
        let tv = self.lower_expr(index, Some(IrTy::Scalar(idx_ty)))?;
        let raw = tv.value.expect_scalar("índice de array")?;
        Ok(self.widen_to_i64(raw, idx_ty))
    }

    fn widen_to_i64(&mut self, val: Value, ty: ScalarTy) -> Value {
        let clif_ty = ty.clif_type(self.pointer_type());
        if clif_ty == clif_types::I64 {
            val
        } else if ty.is_signed() {
            self.builder.ins().sextend(clif_types::I64, val)
        } else {
            self.builder.ins().uextend(clif_types::I64, val)
        }
    }

    fn emit_checked_elem_addr(
        &mut self,
        ptr: Value,
        len: Value,
        idx_i64: Value,
        elem_ty: ScalarTy,
    ) -> Result<Value, CraneliftError> {
        let neg_idx = self
            .builder
            .ins()
            .icmp_imm_s(IntCC::SignedLessThan, idx_i64, 0);
        let ge_len = self
            .builder
            .ins()
            .icmp(IntCC::SignedGreaterThanOrEqual, idx_i64, len);
        let oob = self.builder.ins().bor(neg_idx, ge_len);
        self.builder.ins().trapnz(oob, TrapCode::unwrap_user(2));

        let ptr_ty = self.pointer_type();
        let idx_ptr = if ptr_ty == clif_types::I64 {
            idx_i64
        } else {
            self.builder.ins().ireduce(ptr_ty, idx_i64)
        };
        let elem_bytes = i64::from(elem_ty.clif_type(ptr_ty).bytes());
        let offset = if elem_bytes == 1 {
            idx_ptr
        } else {
            let scale = self.builder.ins().iconst(ptr_ty, elem_bytes);
            self.builder.ins().imul(idx_ptr, scale)
        };
        Ok(self.builder.ins().iadd(ptr, offset))
    }

    fn lower_binary(
        &mut self,
        left: &HirExpr,
        op: BinaryOp,
        right: &HirExpr,
        expected: Option<IrTy>,
    ) -> Result<TypedValue, CraneliftError> {
        let expected_scalar = expected.and_then(IrTy::as_scalar);
        match op {
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Mod => {
                let ty = self
                    .infer_type(left)?
                    .or(self.infer_type(right)?)
                    .and_then(IrTy::as_scalar)
                    .or(expected_scalar)
                    .unwrap_or(ScalarTy::I32);
                if !ty.is_integer() {
                    return Err(CraneliftError::Type(format!(
                        "operador aritmético no válido para tipo '{}'",
                        ty.name()
                    )));
                }
                let l = self
                    .lower_expr(left, Some(IrTy::Scalar(ty)))?
                    .value
                    .expect_scalar("operando izquierdo")?;
                let r = self
                    .lower_expr(right, Some(IrTy::Scalar(ty)))?
                    .value
                    .expect_scalar("operando derecho")?;
                let val = match op {
                    BinaryOp::Add => self.builder.ins().iadd(l, r),
                    BinaryOp::Sub => self.builder.ins().isub(l, r),
                    BinaryOp::Mul => self.builder.ins().imul(l, r),
                    BinaryOp::Div if ty.is_signed() => self.builder.ins().sdiv(l, r),
                    BinaryOp::Div => self.builder.ins().udiv(l, r),
                    BinaryOp::Mod if ty.is_signed() => self.builder.ins().srem(l, r),
                    BinaryOp::Mod => self.builder.ins().urem(l, r),
                    _ => unreachable!(),
                };
                Ok(TypedValue {
                    value: IrValue::Scalar(val),
                    ty: IrTy::Scalar(ty),
                })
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
                    .and_then(IrTy::as_scalar)
                    .unwrap_or(ScalarTy::I32);
                let l = self
                    .lower_expr(left, Some(IrTy::Scalar(operand_ty)))?
                    .value
                    .expect_scalar("comparación izquierda")?;
                let r = self
                    .lower_expr(right, Some(IrTy::Scalar(operand_ty)))?
                    .value
                    .expect_scalar("comparación derecha")?;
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
                let val = self.builder.ins().icmp(cc, l, r);
                Ok(TypedValue {
                    value: IrValue::Scalar(val),
                    ty: IrTy::Scalar(ScalarTy::Bool),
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
        let l = self
            .lower_expr(left, Some(IrTy::Scalar(ScalarTy::Bool)))?
            .value
            .expect_scalar("cortocircuito izquierda")?;
        let rhs_blk = self.builder.create_block();
        let merge_blk = self.builder.create_block();
        self.builder.append_block_param(merge_blk, bool_ty);

        match op {
            BinaryOp::And => {
                self.builder
                    .ins()
                    .brif(l, rhs_blk, &[], merge_blk, &[BlockArg::Value(l)]);
            }
            BinaryOp::Or => {
                self.builder
                    .ins()
                    .brif(l, merge_blk, &[BlockArg::Value(l)], rhs_blk, &[]);
            }
            BinaryOp::Implies => {
                let true_val = self.builder.ins().iconst(bool_ty, 1);
                self.builder
                    .ins()
                    .brif(l, rhs_blk, &[], merge_blk, &[BlockArg::Value(true_val)]);
            }
            _ => unreachable!(),
        }

        self.builder.switch_to_block(rhs_blk);
        self.terminated = false;
        let r = self
            .lower_expr(right, Some(IrTy::Scalar(ScalarTy::Bool)))?
            .value
            .expect_scalar("cortocircuito derecha")?;
        self.builder.ins().jump(merge_blk, &[BlockArg::Value(r)]);

        self.builder.switch_to_block(merge_blk);
        self.terminated = false;
        let merged = self.builder.block_params(merge_blk)[0];
        Ok(TypedValue {
            value: IrValue::Scalar(merged),
            ty: IrTy::Scalar(ScalarTy::Bool),
        })
    }

    fn lower_call(
        &mut self,
        callee: &HirExpr,
        args: &[HirExpr],
        expected: Option<IrTy>,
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

            let mut lowered_args = Vec::with_capacity(args.len() * 2);
            for (arg, param_ty) in args.iter().zip(&sig.params) {
                let tv = self.lower_expr(arg, Some(*param_ty))?;
                tv.value.push_abi_values(&mut lowered_args);
            }

            let func_ref = self.func_ref_for(func_id);
            let call = self.builder.ins().call(func_ref, &lowered_args);
            return Ok(sig.ret.map(|ty| TypedValue {
                value: IrValue::Scalar(self.builder.inst_results(call)[0]),
                ty: IrTy::Scalar(ty),
            }));
        }

        // 2. Builtins de Blodus (`max`, `min`, `abs`, `len`, y E/S).
        if let HirExprKind::Ident(name) = &callee.kind {
            if name == "len" && args.len() == 1 {
                let tv = self.lower_expr(&args[0], None)?;
                if !tv.ty.is_fat() {
                    return Err(CraneliftError::Type(format!(
                        "builtin 'len' requiere un slice [T] o str, encontrado '{}'",
                        tv.ty.name()
                    )));
                }
                let (_, len) = tv.value.expect_fat("len")?;
                return Ok(Some(TypedValue {
                    value: IrValue::Scalar(len),
                    ty: IrTy::Scalar(ScalarTy::I64),
                }));
            }

            if (name == "max" || name == "min") && args.len() == 2 {
                let expected_scalar = expected.and_then(IrTy::as_scalar);
                let ty = self
                    .infer_type(&args[0])?
                    .or(self.infer_type(&args[1])?)
                    .and_then(IrTy::as_scalar)
                    .or(expected_scalar)
                    .unwrap_or(ScalarTy::I32);
                if !ty.is_integer() {
                    return Err(CraneliftError::Type(format!(
                        "builtin '{name}' requiere argumentos enteros, encontrado '{}'",
                        ty.name()
                    )));
                }
                let a = self
                    .lower_expr(&args[0], Some(IrTy::Scalar(ty)))?
                    .value
                    .expect_scalar("builtin")?;
                let b = self
                    .lower_expr(&args[1], Some(IrTy::Scalar(ty)))?
                    .value
                    .expect_scalar("builtin")?;
                let val = match (name.as_str(), ty.is_signed()) {
                    ("max", true) => self.builder.ins().smax(a, b),
                    ("max", false) => self.builder.ins().umax(a, b),
                    ("min", true) => self.builder.ins().smin(a, b),
                    ("min", false) => self.builder.ins().umin(a, b),
                    _ => unreachable!(),
                };
                return Ok(Some(TypedValue {
                    value: IrValue::Scalar(val),
                    ty: IrTy::Scalar(ty),
                }));
            }

            if name == "abs" && args.len() == 1 {
                let expected_scalar = expected.and_then(IrTy::as_scalar);
                let ty = self
                    .infer_type(&args[0])?
                    .and_then(IrTy::as_scalar)
                    .or(expected_scalar)
                    .unwrap_or(ScalarTy::I32);
                if !ty.is_integer() || !ty.is_signed() {
                    return Err(CraneliftError::Type(format!(
                        "builtin 'abs' requiere entero con signo, encontrado '{}'",
                        ty.name()
                    )));
                }
                let a = self
                    .lower_expr(&args[0], Some(IrTy::Scalar(ty)))?
                    .value
                    .expect_scalar("builtin abs")?;
                let val = self.builder.ins().iabs(a);
                return Ok(Some(TypedValue {
                    value: IrValue::Scalar(val),
                    ty: IrTy::Scalar(ty),
                }));
            }

            // `println()` sin argumentos se rebaja a `println("", 0)` sobre la misma firma ABI.
            if name == "println" && args.is_empty() {
                if let Some(sym) = self.registry.get("println").cloned() {
                    let (empty_ptr, zero_len) = self.emit_string_literal("")?;
                    let func_id = self.declare_runtime_symbol(&sym)?;
                    let func_ref = self.func_ref_for(func_id);
                    self.builder.ins().call(func_ref, &[empty_ptr, zero_len]);
                    return Ok(None);
                }
            }

            // `print_int` y `println_int` aceptan cualquier entero escalar y lo extienden a `i64`.
            if (name == "print_int" || name == "println_int") && args.len() == 1 {
                if let Some(sym) = self.registry.get(name).cloned() {
                    let arg_ty = match self.infer_type(&args[0])? {
                        Some(IrTy::Scalar(s)) if s.is_integer() => s,
                        Some(other) => {
                            return Err(CraneliftError::Type(format!(
                                "'{name}' requiere argumento entero, encontrado '{}'",
                                other.name()
                            )));
                        }
                        None => ScalarTy::I64,
                    };
                    let tv = self.lower_expr(&args[0], Some(IrTy::Scalar(arg_ty)))?;
                    let raw = tv.value.expect_scalar(name)?;
                    let widened = self.widen_to_i64(raw, arg_ty);
                    let func_id = self.declare_runtime_symbol(&sym)?;
                    let func_ref = self.func_ref_for(func_id);
                    self.builder.ins().call(func_ref, &[widened]);
                    return Ok(None);
                }
            }

            // 3. Símbolos externos del runtime.
            if let Some(sym) = self.registry.get(name).cloned() {
                if args.len() != sym.params.len() {
                    return Err(CraneliftError::Type(format!(
                        "aridad incorrecta al llamar runtime '{name}': esperados {}, recibidos {}",
                        sym.params.len(),
                        args.len()
                    )));
                }
                let mut lowered_args = Vec::with_capacity(args.len() * 2);
                for (arg, param_ty) in args.iter().zip(&sym.params) {
                    let tv = self.lower_expr(arg, Some(*param_ty))?;
                    tv.value.push_abi_values(&mut lowered_args);
                }

                let func_id = self.declare_runtime_symbol(&sym)?;
                let func_ref = self.func_ref_for(func_id);
                let call = self.builder.ins().call(func_ref, &lowered_args);
                return Ok(sym.ret.map(|ty| TypedValue {
                    value: IrValue::Scalar(self.builder.inst_results(call)[0]),
                    ty: IrTy::Scalar(ty),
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

    fn declare_runtime_symbol(
        &mut self,
        sym: &crate::runtime::RuntimeSymbol,
    ) -> Result<FuncId, CraneliftError> {
        if let Some(&cached) = self.runtime_ids.get(sym.name) {
            return Ok(cached);
        }
        let sig = runtime_signature(self.module, sym);
        let id = self
            .module
            .declare_function(sym.symbol, self.runtime_linkage, &sig)
            .map_err(|e| CraneliftError::Codegen(format!("{e:?}")))?;
        self.runtime_ids.insert(sym.name, id);
        Ok(id)
    }

    fn data_ref_for(&mut self, data_id: DataId) -> GlobalValue {
        if let Some(&cached) = self.data_refs.get(&data_id) {
            return cached;
        }
        let gv = self.module.declare_data_in_func(data_id, self.builder.func);
        self.data_refs.insert(data_id, gv);
        gv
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

fn expr_mentions_ident(expr: &HirExpr, name: &str) -> bool {
    match &expr.kind {
        HirExprKind::Ident(id) => id == name,
        HirExprKind::Unary { expr, .. } => expr_mentions_ident(expr, name),
        HirExprKind::Binary { left, right, .. } => {
            expr_mentions_ident(left, name) || expr_mentions_ident(right, name)
        }
        HirExprKind::Call { callee, args } => {
            expr_mentions_ident(callee, name)
                || args.iter().any(|arg| expr_mentions_ident(arg, name))
        }
        HirExprKind::FieldAccess { object, .. } => expr_mentions_ident(object, name),
        HirExprKind::ArrayLit(elems) => elems.iter().any(|e| expr_mentions_ident(e, name)),
        HirExprKind::Index { object, index } => {
            expr_mentions_ident(object, name) || expr_mentions_ident(index, name)
        }
        HirExprKind::Range { start, end } => {
            expr_mentions_ident(start, name) || expr_mentions_ident(end, name)
        }
        HirExprKind::Quantifier { domain, body, .. } => {
            expr_mentions_ident(domain, name) || expr_mentions_ident(body, name)
        }
        HirExprKind::IntLit(_)
        | HirExprKind::FloatLit(_)
        | HirExprKind::BoolLit(_)
        | HirExprKind::StringLit(_)
        | HirExprKind::Path(_) => false,
    }
}
