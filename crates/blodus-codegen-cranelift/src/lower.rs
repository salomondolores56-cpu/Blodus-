//! Lowering HIR -> Cranelift IR (CLIF) compartido entre los backends JIT y AOT.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

use blodus_ast::{AccessMode, BinaryOp, PatternBindingKind, PatternKind, UnaryOp};
use blodus_hir::{
    resolve_callee, HirBlock, HirExpr, HirExprKind, HirFunction, HirMatchArm, HirMatchArmBody,
    HirModule, HirNodeKind, HirStmt, HirStmtKind, NodeId,
};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::types as clif_types;
use cranelift_codegen::ir::{
    AbiParam, Block, BlockArg, FuncRef, GlobalValue, InstBuilder, MemFlagsData, StackSlot,
    StackSlotData, StackSlotKind, TrapCode, Type, Value,
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Variable};
use cranelift_module::{DataDescription, DataId, FuncId, Linkage, Module};

use crate::error::CraneliftError;
use crate::runtime::{runtime_signature, RuntimeRegistry};
use crate::types::{
    compute_enum_layout, compute_struct_layout, resolve_enum_path, resolve_struct_path,
    resolve_type_expr, slice_elem_stride, EnumLayout, IrTy, ScalarTy, StructLayout,
};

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
    pub(crate) ret: Option<IrTy>,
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

#[derive(Default)]
struct LayoutCache {
    structs: RefCell<HashMap<NodeId, StructLayout>>,
    enums: RefCell<HashMap<NodeId, EnumLayout>>,
}

impl LayoutCache {
    fn struct_layout(&self, id: &NodeId, hir: &HirModule) -> Result<StructLayout, CraneliftError> {
        if let Some(cached) = self.structs.borrow().get(id) {
            return Ok(cached.clone());
        }
        let layout = compute_struct_layout(id, hir)?;
        self.structs.borrow_mut().insert(id.clone(), layout.clone());
        Ok(layout)
    }

    fn enum_layout(&self, id: &NodeId, hir: &HirModule) -> Result<EnumLayout, CraneliftError> {
        if let Some(cached) = self.enums.borrow().get(id) {
            return Ok(cached.clone());
        }
        let layout = compute_enum_layout(id, hir)?;
        self.enums.borrow_mut().insert(id.clone(), layout.clone());
        Ok(layout)
    }

    fn aggregate_size(&self, ty: &IrTy, hir: &HirModule) -> Result<u32, CraneliftError> {
        match ty {
            IrTy::Struct(id) => Ok(self.struct_layout(id, hir)?.size),
            IrTy::Enum(id) => Ok(self.enum_layout(id, hir)?.size),
            other => Err(CraneliftError::Type(format!(
                "se esperaba un tipo agregado (struct/enum), encontrado '{}'",
                other.name()
            ))),
        }
    }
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
    let layouts = LayoutCache::default();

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
            HirNodeKind::Type(_)
            | HirNodeKind::Struct(_)
            | HirNodeKind::Enum(_)
            | HirNodeKind::Component(_) => continue,
        };

        let caller_mod = node.hot_module.as_deref();
        let mut params = Vec::with_capacity(func.params.len());
        for p in &func.params {
            let ty = resolve_type_expr(&p.ty, hir, caller_mod)?;
            if ty.is_aggregate() {
                let _ = layouts.aggregate_size(&ty, hir)?;
            }
            params.push(ty);
        }
        let ret = match &func.return_type {
            Some(ret_ty) => {
                let ty = resolve_type_expr(ret_ty, hir, caller_mod)?;
                if mode == CompileMode::Program && id.as_str() == "main" && !ty.is_scalar() {
                    return Err(CraneliftError::Unsupported(format!(
                        "devolver tipo '{}' desde 'main' no está soportado en backend Cranelift",
                        ty.name()
                    )));
                }
                if ty.is_aggregate() {
                    let _ = layouts.aggregate_size(&ty, hir)?;
                }
                Some(ty)
            }
            None => None,
        };

        let sig = FnSig { params, ret };
        let clif_sig = build_clif_signature(module, &sig);
        let symbol = symbol_name(id);
        let func_id = module
            .declare_function(&symbol, fn_linkage, &clif_sig)
            .map_err(|e| CraneliftError::Codegen(format!("{e:?}")))?;

        declared.insert(
            id.clone(),
            DeclaredFn {
                func_id,
                sig,
                symbol,
            },
        );
    }

    // Pasada 2: emitir el cuerpo en Cranelift IR reutilizando Context y FunctionBuilderContext.
    let mut ctx = module.make_context();
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut runtime_ids: HashMap<&'static str, FuncId> = HashMap::new();
    let mut string_data: HashMap<String, DataId> = HashMap::new();

    let _ = ptr_ty;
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
                &layouts,
                &declared,
                registry,
                &mut runtime_ids,
                runtime_linkage,
                &mut string_data,
                node.hot_module.as_deref(),
                decl.sig.ret.clone(),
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
    if sig.ret.as_ref().is_some_and(IrTy::is_sret_return) {
        clif_sig.params.push(AbiParam::new(ptr_ty));
    }
    for p in &sig.params {
        p.push_abi_params(ptr_ty, &mut clif_sig.params);
    }
    if let Some(IrTy::Scalar(ret)) = &sig.ret {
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
                        HirNodeKind::Type(_)
                        | HirNodeKind::Struct(_)
                        | HirNodeKind::Enum(_)
                        | HirNodeKind::Component(_) => {}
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
                    HirNodeKind::Type(_)
                    | HirNodeKind::Struct(_)
                    | HirNodeKind::Enum(_)
                    | HirNodeKind::Component(_) => {}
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
            HirStmtKind::Arena { capacity, body, .. } => {
                if let Some(cap) = capacity {
                    collect_expr_callees(hir, caller_mod, cap, out);
                }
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
        HirExprKind::StructLit { fields, .. } => {
            for f in fields {
                collect_expr_callees(hir, caller_mod, &f.value, out);
            }
        }
        HirExprKind::Match { scrutinee, arms } => {
            collect_expr_callees(hir, caller_mod, scrutinee, out);
            for arm in arms {
                match &arm.body {
                    HirMatchArmBody::Expr(e) => collect_expr_callees(hir, caller_mod, e, out),
                    HirMatchArmBody::Block(b) => collect_block_callees(hir, caller_mod, b, out),
                }
            }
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
    Slot { slot: StackSlot, size: u32 },
    WritePtr { ptr: Variable, size: u32 },
}

#[derive(Debug, Clone)]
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
    Addr { ptr: Value, size: u32 },
}

impl IrValue {
    fn expect_scalar(self, context: &str) -> Result<Value, CraneliftError> {
        match self {
            Self::Scalar(v) => Ok(v),
            Self::Fat { .. } | Self::Addr { .. } => Err(CraneliftError::Type(format!(
                "se esperaba un valor escalar en {context}"
            ))),
        }
    }

    fn expect_fat(self, context: &str) -> Result<(Value, Value), CraneliftError> {
        match self {
            Self::Fat { ptr, len } => Ok((ptr, len)),
            Self::Scalar(_) | Self::Addr { .. } => Err(CraneliftError::Type(format!(
                "se esperaba un slice/str en {context}"
            ))),
        }
    }

    fn expect_addr(self, context: &str) -> Result<(Value, u32), CraneliftError> {
        match self {
            Self::Addr { ptr, size } => Ok((ptr, size)),
            Self::Scalar(_) | Self::Fat { .. } => Err(CraneliftError::Type(format!(
                "se esperaba un struct o enum en {context}"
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
            Self::Addr { ptr, .. } => out.push(ptr),
        }
    }
}

#[derive(Debug, Clone)]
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
    layouts: &'a LayoutCache,
    fns: &'a BTreeMap<NodeId, DeclaredFn>,
    registry: &'a RuntimeRegistry,
    runtime_ids: &'a mut HashMap<&'static str, FuncId>,
    runtime_linkage: Linkage,
    string_data: &'a mut HashMap<String, DataId>,
    caller_mod: Option<&'a str>,
    ret: Option<IrTy>,
    sret_ptr: Option<Value>,
    scopes: Vec<HashMap<String, Local>>,
    arena_stack: Vec<Variable>,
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
        layouts: &'a LayoutCache,
        fns: &'a BTreeMap<NodeId, DeclaredFn>,
        registry: &'a RuntimeRegistry,
        runtime_ids: &'a mut HashMap<&'static str, FuncId>,
        runtime_linkage: Linkage,
        string_data: &'a mut HashMap<String, DataId>,
        caller_mod: Option<&'a str>,
        ret: Option<IrTy>,
    ) -> Self {
        Self {
            builder,
            module,
            hir,
            layouts,
            fns,
            registry,
            runtime_ids,
            runtime_linkage,
            string_data,
            caller_mod,
            ret,
            sret_ptr: None,
            scopes: vec![HashMap::new()],
            arena_stack: Vec::new(),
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
        if self.ret.as_ref().is_some_and(IrTy::is_sret_return) {
            self.sret_ptr = Some(entry_params[0]);
            param_idx = 1;
        }

        for (param, ty) in func.params.iter().zip(sig.params.iter()) {
            let is_write = param.ty.access == Some(AccessMode::Write);
            let storage = match ty {
                IrTy::Scalar(scalar) => {
                    let val = entry_params[param_idx];
                    param_idx += 1;
                    let var = self.builder.declare_var(scalar.clif_type(ptr_ty));
                    self.builder.def_var(var, val);
                    LocalStorage::Scalar(var)
                }
                IrTy::Arena => {
                    let val = entry_params[param_idx];
                    param_idx += 1;
                    let var = self.builder.declare_var(ptr_ty);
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
                IrTy::Struct(_) | IrTy::Enum(_) => {
                    let passed_ptr = entry_params[param_idx];
                    param_idx += 1;
                    let size = self.layouts.aggregate_size(ty, self.hir)?;
                    if is_write {
                        let ptr_var = self.builder.declare_var(ptr_ty);
                        self.builder.def_var(ptr_var, passed_ptr);
                        LocalStorage::WritePtr { ptr: ptr_var, size }
                    } else {
                        let slot = self.alloc_aggregate_slot(size);
                        let dst_ptr = self.builder.ins().stack_addr(ptr_ty, slot, 0);
                        self.emit_copy_words(passed_ptr, dst_ptr, size);
                        LocalStorage::Slot { slot, size }
                    }
                }
            };
            self.insert_local(
                param.name.clone(),
                Local {
                    storage,
                    ty: ty.clone(),
                    mutable: ty.is_aggregate() && is_write,
                    slice_writable: is_write,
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

    fn alloc_aggregate_slot(&mut self, size: u32) -> StackSlot {
        self.builder.create_sized_stack_slot(StackSlotData::new(
            StackSlotKind::ExplicitSlot,
            size.max(8),
            3,
        ))
    }

    fn emit_copy_words(&mut self, src: Value, dst: Value, size: u32) {
        let words = size / 8;
        if words == 0 {
            return;
        }
        let trusted = MemFlagsData::trusted();
        if words <= 8 {
            for i in 0..words {
                let offset = (i * 8) as i32;
                let word = self
                    .builder
                    .ins()
                    .load(clif_types::I64, trusted, src, offset);
                self.builder.ins().store(trusted, word, dst, offset);
            }
            return;
        }

        let ptr_ty = self.pointer_type();
        let idx_var = self.builder.declare_var(ptr_ty);
        let zero = self.builder.ins().iconst(ptr_ty, 0);
        let limit = self.builder.ins().iconst(ptr_ty, i64::from(size));
        self.builder.def_var(idx_var, zero);

        let loop_hdr = self.builder.create_block();
        let loop_body = self.builder.create_block();
        let done = self.builder.create_block();

        self.builder.ins().jump(loop_hdr, &[]);

        self.builder.switch_to_block(loop_hdr);
        let cur = self.builder.use_var(idx_var);
        let more = self.builder.ins().icmp(IntCC::UnsignedLessThan, cur, limit);
        self.builder.ins().brif(more, loop_body, &[], done, &[]);

        self.builder.switch_to_block(loop_body);
        let cur_b = self.builder.use_var(idx_var);
        let s_addr = self.builder.ins().iadd(src, cur_b);
        let d_addr = self.builder.ins().iadd(dst, cur_b);
        let word = self.builder.ins().load(clif_types::I64, trusted, s_addr, 0);
        self.builder.ins().store(trusted, word, d_addr, 0);
        let next = self.builder.ins().iadd_imm_s(cur_b, 8);
        self.builder.def_var(idx_var, next);
        self.builder.ins().jump(loop_hdr, &[]);

        self.builder.switch_to_block(done);
    }

    fn emit_offset_ptr(&mut self, base: Value, offset: u32) -> Value {
        if offset == 0 {
            base
        } else {
            self.builder.ins().iadd_imm_s(base, i64::from(offset))
        }
    }

    fn emit_store_to_slot(
        &mut self,
        base: Value,
        offset: u32,
        ty: &IrTy,
        val: IrValue,
    ) -> Result<(), CraneliftError> {
        let trusted = MemFlagsData::trusted();
        let ptr_ty = self.pointer_type();
        match ty {
            IrTy::Scalar(scalar) => {
                let raw = val.expect_scalar("almacenamiento en campo")?;
                let widened = self.widen_to_i64(raw, *scalar);
                self.builder
                    .ins()
                    .store(trusted, widened, base, offset as i32);
            }
            IrTy::Arena => {
                let raw = val.expect_scalar("almacenamiento de Arena")?;
                let widened = if ptr_ty == clif_types::I64 {
                    raw
                } else {
                    self.builder.ins().uextend(clif_types::I64, raw)
                };
                self.builder
                    .ins()
                    .store(trusted, widened, base, offset as i32);
            }
            IrTy::Str | IrTy::Slice(_) => {
                let (ptr, len) = val.expect_fat("almacenamiento de fat-pointer")?;
                let ptr_i64 = if ptr_ty == clif_types::I64 {
                    ptr
                } else {
                    self.builder.ins().uextend(clif_types::I64, ptr)
                };
                self.builder
                    .ins()
                    .store(trusted, ptr_i64, base, offset as i32);
                self.builder
                    .ins()
                    .store(trusted, len, base, (offset + 8) as i32);
            }
            IrTy::Struct(_) | IrTy::Enum(_) => {
                let (src_ptr, size) = val.expect_addr("copia de campo agregado")?;
                let dst_ptr = self.emit_offset_ptr(base, offset);
                self.emit_copy_words(src_ptr, dst_ptr, size);
            }
        }
        Ok(())
    }

    fn emit_load_from_slot(
        &mut self,
        base: Value,
        offset: u32,
        ty: &IrTy,
    ) -> Result<TypedValue, CraneliftError> {
        let trusted = MemFlagsData::trusted();
        let ptr_ty = self.pointer_type();
        let value = match ty {
            IrTy::Scalar(scalar) => {
                let raw_i64 =
                    self.builder
                        .ins()
                        .load(clif_types::I64, trusted, base, offset as i32);
                let target_clif = scalar.clif_type(ptr_ty);
                let narrowed = if target_clif == clif_types::I64 {
                    raw_i64
                } else {
                    self.builder.ins().ireduce(target_clif, raw_i64)
                };
                IrValue::Scalar(narrowed)
            }
            IrTy::Arena => {
                let raw_i64 =
                    self.builder
                        .ins()
                        .load(clif_types::I64, trusted, base, offset as i32);
                let ptr = if ptr_ty == clif_types::I64 {
                    raw_i64
                } else {
                    self.builder.ins().ireduce(ptr_ty, raw_i64)
                };
                IrValue::Scalar(ptr)
            }
            IrTy::Str | IrTy::Slice(_) => {
                let ptr_i64 =
                    self.builder
                        .ins()
                        .load(clif_types::I64, trusted, base, offset as i32);
                let ptr = if ptr_ty == clif_types::I64 {
                    ptr_i64
                } else {
                    self.builder.ins().ireduce(ptr_ty, ptr_i64)
                };
                let len =
                    self.builder
                        .ins()
                        .load(clif_types::I64, trusted, base, (offset + 8) as i32);
                IrValue::Fat { ptr, len }
            }
            IrTy::Struct(_) | IrTy::Enum(_) => {
                let size = self.layouts.aggregate_size(ty, self.hir)?;
                let addr = self.emit_offset_ptr(base, offset);
                IrValue::Addr { ptr: addr, size }
            }
        };
        Ok(TypedValue {
            value,
            ty: ty.clone(),
        })
    }

    fn emit_store_slice_elem(
        &mut self,
        base: Value,
        offset: u32,
        elem_ty: &IrTy,
        val: IrValue,
    ) -> Result<(), CraneliftError> {
        if matches!(elem_ty, IrTy::Scalar(_) | IrTy::Arena) {
            let raw = val.expect_scalar("elemento de slice")?;
            self.builder
                .ins()
                .store(MemFlagsData::trusted(), raw, base, offset as i32);
            Ok(())
        } else {
            self.emit_store_to_slot(base, offset, elem_ty, val)
        }
    }

    fn emit_load_slice_elem(
        &mut self,
        elem_addr: Value,
        elem_ty: &IrTy,
    ) -> Result<TypedValue, CraneliftError> {
        if let IrTy::Scalar(scalar) = elem_ty {
            let clif_elem_ty = scalar.clif_type(self.pointer_type());
            let val = self
                .builder
                .ins()
                .load(clif_elem_ty, MemFlagsData::trusted(), elem_addr, 0);
            Ok(TypedValue {
                value: IrValue::Scalar(val),
                ty: elem_ty.clone(),
            })
        } else if matches!(elem_ty, IrTy::Arena) {
            let ptr_ty = self.pointer_type();
            let val = self
                .builder
                .ins()
                .load(ptr_ty, MemFlagsData::trusted(), elem_addr, 0);
            Ok(TypedValue {
                value: IrValue::Scalar(val),
                ty: IrTy::Arena,
            })
        } else {
            self.emit_load_from_slot(elem_addr, 0, elem_ty)
        }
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
                return Some(local.clone());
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
                        let clif_ty = match &tv.ty {
                            IrTy::Scalar(s) => s.clif_type(ptr_ty),
                            IrTy::Arena => ptr_ty,
                            _ => {
                                return Err(CraneliftError::Type(format!(
                                    "tipo '{}' no es un valor escalar",
                                    tv.ty.name()
                                )));
                            }
                        };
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
                    IrValue::Addr { ptr: src_ptr, size } => {
                        let slot = self.alloc_aggregate_slot(size);
                        let dst_ptr = self.builder.ins().stack_addr(ptr_ty, slot, 0);
                        self.emit_copy_words(src_ptr, dst_ptr, size);
                        LocalStorage::Slot { slot, size }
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
                    let tv = self.lower_expr(value, Some(local.ty.clone()))?;
                    let ptr_ty = self.pointer_type();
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
                        (
                            LocalStorage::Slot { slot, size },
                            IrValue::Addr {
                                ptr: src_ptr,
                                size: src_size,
                            },
                        ) => {
                            if size != src_size {
                                return Err(CraneliftError::Type(format!(
                                    "tamaño incompatible en asignación para '{name}'"
                                )));
                            }
                            let dst_ptr = self.builder.ins().stack_addr(ptr_ty, slot, 0);
                            self.emit_copy_words(src_ptr, dst_ptr, size);
                        }
                        (
                            LocalStorage::WritePtr { ptr: ptr_var, size },
                            IrValue::Addr {
                                ptr: src_ptr,
                                size: src_size,
                            },
                        ) => {
                            if size != src_size {
                                return Err(CraneliftError::Type(format!(
                                    "tamaño incompatible en asignación para '{name}'"
                                )));
                            }
                            let dst_ptr = self.builder.use_var(ptr_var);
                            self.emit_copy_words(src_ptr, dst_ptr, size);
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
                    let val_tv = self.lower_expr(value, Some((*elem_ty).clone()))?;
                    let elem_addr = self.emit_checked_elem_addr(ptr, len, idx_i64, &elem_ty)?;
                    self.emit_store_slice_elem(elem_addr, 0, &elem_ty, val_tv.value)?;
                }
                HirExprKind::FieldAccess { .. } => {
                    self.lower_field_assign(target, value)?;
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
            HirStmtKind::Arena {
                name,
                capacity,
                body,
            } => {
                let cap_val = match capacity {
                    Some(cap_expr) => {
                        let cap_ty = match self.infer_type(cap_expr)? {
                            Some(IrTy::Scalar(s)) if s.is_integer() => s,
                            Some(other) => {
                                return Err(CraneliftError::Type(format!(
                                    "la capacidad de 'arena' debe ser entera, encontrado '{}'",
                                    other.name()
                                )));
                            }
                            None => ScalarTy::I64,
                        };
                        let tv = self.lower_expr(cap_expr, Some(IrTy::Scalar(cap_ty)))?;
                        let raw = tv.value.expect_scalar("capacidad de arena")?;
                        self.widen_to_i64(raw, cap_ty)
                    }
                    None => self.builder.ins().iconst(clif_types::I64, 4096),
                };
                let arena_ptr = self.emit_arena_new(cap_val)?;
                let ptr_ty = self.pointer_type();
                let arena_var = self.builder.declare_var(ptr_ty);
                self.builder.def_var(arena_var, arena_ptr);

                self.arena_stack.push(arena_var);
                self.push_scope();
                self.insert_local(
                    name.clone(),
                    Local {
                        storage: LocalStorage::Scalar(arena_var),
                        ty: IrTy::Arena,
                        mutable: false,
                        slice_writable: false,
                    },
                );
                self.lower_block(body)?;
                self.pop_scope();
                self.arena_stack.pop();

                if !self.terminated {
                    self.emit_arena_free(arena_var)?;
                }
            }
            HirStmtKind::Return(Some(expr)) => {
                let expected = self.ret.clone().ok_or_else(|| {
                    CraneliftError::Type(
                        "la función no declara valor de retorno pero ejecuta 'return <expr>'"
                            .to_string(),
                    )
                })?;
                let tv = self.lower_expr(expr, Some(expected.clone()))?;
                if expected.is_sret_return() {
                    let sret_ptr = self.sret_ptr.ok_or_else(|| {
                        CraneliftError::Codegen(
                            "sret_ptr ausente al retornar valor no escalar".to_string(),
                        )
                    })?;
                    if expected.is_aggregate() {
                        let (src_ptr, size) = tv.value.expect_addr("return")?;
                        self.emit_copy_words(src_ptr, sret_ptr, size);
                    } else {
                        self.emit_store_to_slot(sret_ptr, 0, &expected, tv.value)?;
                    }
                    self.emit_free_active_arenas()?;
                    self.builder.ins().return_(&[]);
                } else {
                    let val = tv.value.expect_scalar("return")?;
                    self.emit_free_active_arenas()?;
                    self.builder.ins().return_(&[val]);
                }
                self.terminated = true;
            }
            HirStmtKind::Return(None) => {
                if self.ret.is_some() {
                    return Err(CraneliftError::Type(
                        "la función declara valor de retorno pero ejecuta 'return;' vacío"
                            .to_string(),
                    ));
                }
                self.emit_free_active_arenas()?;
                self.builder.ins().return_(&[]);
                self.terminated = true;
            }
            HirStmtKind::Expr(expr) => {
                self.lower_discarded_expr(expr)?;
            }
        }
        Ok(())
    }

    fn lower_discarded_expr(&mut self, expr: &HirExpr) -> Result<(), CraneliftError> {
        match &expr.kind {
            HirExprKind::Call { callee, args } => {
                let _ = self.lower_call(callee, args, None)?;
            }
            HirExprKind::Match { scrutinee, arms } => {
                let _ = self.lower_match(scrutinee, arms, None, false)?;
            }
            _ => {
                let _ = self.lower_expr(expr, None)?;
            }
        }
        Ok(())
    }

    fn lower_field_assign(
        &mut self,
        target: &HirExpr,
        value: &HirExpr,
    ) -> Result<(), CraneliftError> {
        let mut fields_rev = Vec::new();
        let mut cur = target;
        while let HirExprKind::FieldAccess { object, field } = &cur.kind {
            fields_rev.push(field.as_str());
            cur = object;
        }

        let ptr_ty = self.pointer_type();
        let (mut cur_ptr, mut cur_ty) = match &cur.kind {
            HirExprKind::Ident(root_name) => {
                let local = self.lookup_local(root_name).ok_or_else(|| {
                    CraneliftError::Type(format!("variable no declarada '{root_name}'"))
                })?;
                if !local.mutable {
                    return Err(CraneliftError::Type(format!(
                        "no se puede modificar campo de la vinculación inmutable '{root_name}'"
                    )));
                }
                let ptr = match local.storage {
                    LocalStorage::Slot { slot, .. } => {
                        self.builder.ins().stack_addr(ptr_ty, slot, 0)
                    }
                    LocalStorage::WritePtr { ptr: pv, .. } => self.builder.use_var(pv),
                    LocalStorage::Scalar(_) | LocalStorage::Fat { .. } => {
                        return Err(CraneliftError::Type(format!(
                            "no se puede acceder a campo sobre '{root_name}' de tipo '{}'",
                            local.ty.name()
                        )));
                    }
                };
                (ptr, local.ty)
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
                let (ptr, len) = obj_tv.value.expect_fat("asignación indexada de campo")?;
                let idx_i64 = self.lower_index_as_i64(index)?;
                let elem_addr = self.emit_checked_elem_addr(ptr, len, idx_i64, &elem_ty)?;
                (elem_addr, *elem_ty)
            }
            _ => {
                return Err(CraneliftError::Type(
                    "no se puede asignar a un campo de una expresión que no es un lvalue"
                        .to_string(),
                ));
            }
        };

        let mut total_offset = 0u32;
        for field_name in fields_rev.into_iter().rev() {
            let IrTy::Struct(struct_id) = &cur_ty else {
                return Err(CraneliftError::Type(format!(
                    "acceso al campo '.{field_name}' sobre tipo no-struct '{}'",
                    cur_ty.name()
                )));
            };
            let layout = self.layouts.struct_layout(struct_id, self.hir)?;
            let fl = layout
                .fields
                .iter()
                .find(|f| f.name == field_name)
                .ok_or_else(|| {
                    CraneliftError::Type(format!(
                        "campo desconocido '{field_name}' en struct '{struct_id}'"
                    ))
                })?;
            total_offset = total_offset
                .checked_add(fl.offset)
                .ok_or_else(|| CraneliftError::Codegen("desbordamiento de offset".to_string()))?;
            cur_ty = fl.ty.clone();
        }

        cur_ptr = self.emit_offset_ptr(cur_ptr, total_offset);
        let val_tv = self.lower_expr(value, Some(cur_ty.clone()))?;
        self.emit_store_to_slot(cur_ptr, 0, &cur_ty, val_tv.value)?;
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
        let start_ty = self.infer_type(start)?.and_then(|t| t.as_scalar());
        let end_ty = self.infer_type(end)?.and_then(|t| t.as_scalar());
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
                HirStmtKind::Arena {
                    name,
                    capacity,
                    body,
                } => {
                    if let Some(cap) = capacity {
                        if expr_mentions_ident(cap, var_name) {
                            return Some(ScalarTy::I64);
                        }
                        if let Some(h) = self.hint_from_expr(var_name, cap) {
                            return Some(h);
                        }
                    }
                    if name != var_name {
                        if let Some(h) = self.infer_local_hint(var_name, &body.stmts) {
                            return Some(h);
                        }
                    }
                }
                HirStmtKind::Return(Some(expr)) => {
                    if expr_mentions_ident(expr, var_name) {
                        if let Some(IrTy::Scalar(ret)) = &self.ret {
                            if ret.is_integer() {
                                return Some(*ret);
                            }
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
                if let HirExprKind::Ident(name) = &callee.kind {
                    if name == "arena_alloc_array"
                        && args.len() == 3
                        && expr_mentions_ident(&args[1], var_name)
                    {
                        return Some(ScalarTy::I64);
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
            HirExprKind::StructLit { path, fields } => {
                if let Ok(struct_id) = resolve_struct_path(self.hir, self.caller_mod, path) {
                    if let Ok(layout) = self.layouts.struct_layout(&struct_id, self.hir) {
                        for f in fields {
                            if expr_mentions_ident(&f.value, var_name) {
                                if let Some(fl) = layout.fields.iter().find(|fl| fl.name == f.name)
                                {
                                    if let Some(s) = fl.ty.as_scalar().filter(|s| s.is_integer()) {
                                        return Some(s);
                                    }
                                }
                            }
                        }
                    }
                }
                for f in fields {
                    if let Some(h) = self.hint_from_expr(var_name, &f.value) {
                        return Some(h);
                    }
                }
                None
            }
            HirExprKind::Match { scrutinee, arms } => {
                if let Some(h) = self.hint_from_expr(var_name, scrutinee) {
                    return Some(h);
                }
                for arm in arms {
                    match &arm.body {
                        HirMatchArmBody::Expr(e) => {
                            if let Some(h) = self.hint_from_expr(var_name, e) {
                                return Some(h);
                            }
                        }
                        HirMatchArmBody::Block(b) => {
                            if let Some(h) = self.infer_local_hint(var_name, &b.stmts) {
                                return Some(h);
                            }
                        }
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn infer_match_type(
        &self,
        scrutinee: &HirExpr,
        arms: &[HirMatchArm],
        env: &HashMap<String, IrTy>,
    ) -> Result<Option<IrTy>, CraneliftError> {
        let scrut_ty = self.infer_type_in_env(scrutinee, env).ok().flatten();
        let enum_layout = match &scrut_ty {
            Some(IrTy::Enum(enum_id)) => self.layouts.enum_layout(enum_id, self.hir).ok(),
            _ => None,
        };

        for arm in arms {
            let mut arm_env = env.clone();
            if let (Some(layout), PatternKind::Variant { path, bindings }) =
                (&enum_layout, &arm.pattern.kind)
            {
                if let Some(variant_name) = path.last() {
                    if let Some(vl) = layout.variants.iter().find(|v| v.name == *variant_name) {
                        for (binding, (_, fty)) in bindings.iter().zip(&vl.fields) {
                            if let PatternBindingKind::Ident(b_name) = &binding.kind {
                                arm_env.insert(b_name.clone(), fty.clone());
                            }
                        }
                    }
                }
            }

            match &arm.body {
                HirMatchArmBody::Expr(e) => {
                    if let Some(ty) = self.infer_type_in_env(e, &arm_env)? {
                        return Ok(Some(ty));
                    }
                }
                HirMatchArmBody::Block(b) => {
                    if !block_definitely_diverges(b) {
                        return Ok(None);
                    }
                }
            }
        }
        Ok(None)
    }

    fn infer_type(&self, expr: &HirExpr) -> Result<Option<IrTy>, CraneliftError> {
        let empty = HashMap::new();
        self.infer_type_in_env(expr, &empty)
    }

    fn infer_type_in_env(
        &self,
        expr: &HirExpr,
        env: &HashMap<String, IrTy>,
    ) -> Result<Option<IrTy>, CraneliftError> {
        match &expr.kind {
            HirExprKind::IntLit(_) => Ok(None),
            HirExprKind::BoolLit(_) => Ok(Some(IrTy::Scalar(ScalarTy::Bool))),
            HirExprKind::StringLit(_) => Ok(Some(IrTy::Str)),
            HirExprKind::Ident(name) => {
                if let Some(ty) = env.get(name) {
                    return Ok(Some(ty.clone()));
                }
                let local = self.lookup_local(name).ok_or_else(|| {
                    CraneliftError::Type(format!("variable no declarada '{name}'"))
                })?;
                Ok(Some(local.ty))
            }
            HirExprKind::Path(segs) => {
                if segs.len() >= 2 {
                    let enum_path = &segs[..segs.len() - 1];
                    let enum_id = resolve_enum_path(self.hir, self.caller_mod, enum_path)?;
                    return Ok(Some(IrTy::Enum(enum_id)));
                }
                Err(CraneliftError::Unsupported(
                    "rutas simples como valor aún no soportadas en backend Cranelift".to_string(),
                ))
            }
            HirExprKind::Unary {
                op: UnaryOp::Neg,
                expr: inner,
            } => self.infer_type_in_env(inner, env),
            HirExprKind::Unary {
                op: UnaryOp::Not, ..
            } => Ok(Some(IrTy::Scalar(ScalarTy::Bool))),
            HirExprKind::Binary { left, op, right } => match op {
                BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Mod => {
                    Ok(self
                        .infer_type_in_env(left, env)?
                        .or(self.infer_type_in_env(right, env)?))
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
                    if let Some(ty) = self.infer_type_in_env(elem, env)? {
                        return Ok(Some(IrTy::Slice(Box::new(ty))));
                    }
                }
                Ok(Some(IrTy::Slice(Box::new(IrTy::Scalar(ScalarTy::I64)))))
            }
            HirExprKind::Index { object, .. } => {
                let obj_ty = self.infer_type_in_env(object, env)?.ok_or_else(|| {
                    CraneliftError::Type(
                        "no se pudo inferir el tipo del array indexado".to_string(),
                    )
                })?;
                match obj_ty {
                    IrTy::Slice(elem) => Ok(Some(*elem)),
                    other => Err(CraneliftError::Type(format!(
                        "la indexación requiere un slice [T], encontrado '{}'",
                        other.name()
                    ))),
                }
            }
            HirExprKind::StructLit { path, .. } => {
                let struct_id = resolve_struct_path(self.hir, self.caller_mod, path)?;
                Ok(Some(IrTy::Struct(struct_id)))
            }
            HirExprKind::FieldAccess { object, field } => {
                let obj_ty = self.infer_type_in_env(object, env)?.ok_or_else(|| {
                    CraneliftError::Type(format!(
                        "no se pudo inferir el tipo receptor para '.{field}'"
                    ))
                })?;
                match obj_ty {
                    IrTy::Struct(struct_id) => {
                        let layout = self.layouts.struct_layout(&struct_id, self.hir)?;
                        let fl =
                            layout
                                .fields
                                .iter()
                                .find(|f| f.name == *field)
                                .ok_or_else(|| {
                                    CraneliftError::Type(format!(
                                        "campo desconocido '{field}' en struct '{struct_id}'"
                                    ))
                                })?;
                        Ok(Some(fl.ty.clone()))
                    }
                    other => Err(CraneliftError::Unsupported(format!(
                        "acceso al campo '.{field}' sobre '{}' no soportado en backend Cranelift",
                        other.name()
                    ))),
                }
            }
            HirExprKind::Match { scrutinee, arms } => self.infer_match_type(scrutinee, arms, env),
            HirExprKind::Call { callee, args } => {
                if let Some(target_id) = resolve_callee(self.hir, self.caller_mod, callee) {
                    let decl = self.fns.get(&target_id).ok_or_else(|| {
                        CraneliftError::Unsupported(format!(
                            "llamada a '{target_id}' no incluida en el plan de compilación"
                        ))
                    })?;
                    return decl.sig.ret.clone().map(Some).ok_or_else(|| {
                        CraneliftError::Type(format!(
                            "la función '{target_id}' no devuelve un valor"
                        ))
                    });
                }
                if let HirExprKind::Path(segs) = &callee.kind {
                    if segs.len() >= 2 {
                        let enum_path = &segs[..segs.len() - 1];
                        let enum_id = resolve_enum_path(self.hir, self.caller_mod, enum_path)?;
                        return Ok(Some(IrTy::Enum(enum_id)));
                    }
                }
                if let HirExprKind::Ident(name) = &callee.kind {
                    if name == "len" && args.len() == 1 {
                        return Ok(Some(IrTy::Scalar(ScalarTy::I64)));
                    }
                    if (name == "max" || name == "min") && args.len() == 2 {
                        return Ok(self
                            .infer_type_in_env(&args[0], env)?
                            .or(self.infer_type_in_env(&args[1], env)?));
                    }
                    if name == "abs" && args.len() == 1 {
                        return self.infer_type_in_env(&args[0], env);
                    }
                    if name == "arena_alloc_array" && args.len() == 3 {
                        let elem_ty = self
                            .infer_type_in_env(&args[2], env)?
                            .unwrap_or(IrTy::Scalar(ScalarTy::I64));
                        return Ok(Some(IrTy::Slice(Box::new(elem_ty))));
                    }
                    if (name == "arena_clone_str" && args.len() == 2)
                        || (name == "arena_concat_str" && args.len() == 3)
                    {
                        return Ok(Some(IrTy::Str));
                    }
                    if !name.starts_with("blodus_arena_") {
                        if let Some(sym) = self.registry.get(name) {
                            return sym.ret.map(|s| Some(IrTy::Scalar(s))).ok_or_else(|| {
                                CraneliftError::Type(format!(
                                    "la función de runtime '{name}' no devuelve un valor"
                                ))
                            });
                        }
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
                let ptr_ty = self.pointer_type();
                let value = match local.storage {
                    LocalStorage::Scalar(var) => IrValue::Scalar(self.builder.use_var(var)),
                    LocalStorage::Fat { ptr, len } => IrValue::Fat {
                        ptr: self.builder.use_var(ptr),
                        len: self.builder.use_var(len),
                    },
                    LocalStorage::Slot { slot, size } => IrValue::Addr {
                        ptr: self.builder.ins().stack_addr(ptr_ty, slot, 0),
                        size,
                    },
                    LocalStorage::WritePtr { ptr, size } => IrValue::Addr {
                        ptr: self.builder.use_var(ptr),
                        size,
                    },
                };
                TypedValue {
                    value,
                    ty: local.ty,
                }
            }
            HirExprKind::Path(segs) => self.lower_enum_unit_path(segs)?,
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
                    let inner_tv = self.lower_expr(inner, expected.clone())?;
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
                self.lower_binary(left, *op, right, expected.clone())?
            }
            HirExprKind::ArrayLit(elems) => self.lower_array_lit(elems, expected.clone())?,
            HirExprKind::Index { object, index } => self.lower_index(object, index)?,
            HirExprKind::StructLit { path, fields } => self.lower_struct_lit(path, fields)?,
            HirExprKind::FieldAccess { object, field } => self.lower_field_access(object, field)?,
            HirExprKind::Match { scrutinee, arms } => self
                .lower_match(scrutinee, arms, expected.clone(), true)?
                .ok_or_else(|| {
                    CraneliftError::Type("expresión 'match' no produce un valor".to_string())
                })?,
            HirExprKind::Call { callee, args } => self
                .lower_call(callee, args, expected.clone())?
                .ok_or_else(|| {
                    CraneliftError::Type("la llamada no devuelve un valor utilizable".to_string())
                })?,
            HirExprKind::FloatLit(_) => {
                return Err(CraneliftError::Unsupported(
                    "literales flotantes aún no soportados en backend Cranelift".to_string(),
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

    fn lower_struct_lit(
        &mut self,
        path: &[String],
        fields: &[blodus_hir::HirStructLitField],
    ) -> Result<TypedValue, CraneliftError> {
        let struct_id = resolve_struct_path(self.hir, self.caller_mod, path)?;
        let layout = self.layouts.struct_layout(&struct_id, self.hir)?;

        let mut seen = BTreeSet::new();
        for lit_f in fields {
            if !seen.insert(lit_f.name.as_str()) {
                return Err(CraneliftError::Type(format!(
                    "campo duplicado '{}' en literal '{struct_id}'",
                    lit_f.name
                )));
            }
            if !layout.fields.iter().any(|fl| fl.name == lit_f.name) {
                return Err(CraneliftError::Type(format!(
                    "campo desconocido '{}' en literal '{struct_id}'",
                    lit_f.name
                )));
            }
        }
        for fl in &layout.fields {
            if !seen.contains(fl.name.as_str()) {
                return Err(CraneliftError::Type(format!(
                    "falta el campo '{}' en literal '{struct_id}'",
                    fl.name
                )));
            }
        }

        let ptr_ty = self.pointer_type();
        let slot = self.alloc_aggregate_slot(layout.size);
        let base_ptr = self.builder.ins().stack_addr(ptr_ty, slot, 0);

        for lit_f in fields {
            let fl = layout
                .fields
                .iter()
                .find(|f| f.name == lit_f.name)
                .expect("field existence validated above");
            let tv = self.lower_expr(&lit_f.value, Some(fl.ty.clone()))?;
            self.emit_store_to_slot(base_ptr, fl.offset, &fl.ty, tv.value)?;
        }

        Ok(TypedValue {
            value: IrValue::Addr {
                ptr: base_ptr,
                size: layout.size,
            },
            ty: IrTy::Struct(struct_id),
        })
    }

    fn lower_field_access(
        &mut self,
        object: &HirExpr,
        field: &str,
    ) -> Result<TypedValue, CraneliftError> {
        let obj_tv = self.lower_expr(object, None)?;
        let IrTy::Struct(struct_id) = &obj_tv.ty else {
            return Err(CraneliftError::Unsupported(format!(
                "acceso al campo '.{field}' sobre '{}' no soportado en backend Cranelift",
                obj_tv.ty.name()
            )));
        };
        let (base_ptr, _) = obj_tv.value.expect_addr("acceso a campo")?;
        let layout = self.layouts.struct_layout(struct_id, self.hir)?;
        let fl = layout
            .fields
            .iter()
            .find(|f| f.name == field)
            .ok_or_else(|| {
                CraneliftError::Type(format!(
                    "campo desconocido '{field}' en struct '{struct_id}'"
                ))
            })?;
        self.emit_load_from_slot(base_ptr, fl.offset, &fl.ty)
    }

    fn lower_enum_unit_path(&mut self, segs: &[String]) -> Result<TypedValue, CraneliftError> {
        if segs.len() < 2 {
            return Err(CraneliftError::Unsupported(
                "rutas simples como valor aún no soportadas en backend Cranelift".to_string(),
            ));
        }
        let enum_path = &segs[..segs.len() - 1];
        let variant_name = segs.last().unwrap();
        let enum_id = resolve_enum_path(self.hir, self.caller_mod, enum_path)?;
        let layout = self.layouts.enum_layout(&enum_id, self.hir)?;
        let vl = layout
            .variants
            .iter()
            .find(|v| v.name == *variant_name)
            .ok_or_else(|| {
                CraneliftError::Type(format!("variante desconocida '{enum_id}::{variant_name}'"))
            })?;
        if !vl.fields.is_empty() {
            return Err(CraneliftError::Type(format!(
                "la variante '{enum_id}::{variant_name}' requiere {} argumento(s)",
                vl.fields.len()
            )));
        }

        let ptr_ty = self.pointer_type();
        let slot = self.alloc_aggregate_slot(layout.size);
        let base_ptr = self.builder.ins().stack_addr(ptr_ty, slot, 0);
        let tag_val = self.builder.ins().iconst(clif_types::I64, vl.tag);
        self.builder
            .ins()
            .store(MemFlagsData::trusted(), tag_val, base_ptr, 0);

        Ok(TypedValue {
            value: IrValue::Addr {
                ptr: base_ptr,
                size: layout.size,
            },
            ty: IrTy::Enum(enum_id),
        })
    }

    fn lower_enum_constructor(
        &mut self,
        segs: &[String],
        args: &[HirExpr],
    ) -> Result<TypedValue, CraneliftError> {
        let enum_path = &segs[..segs.len() - 1];
        let variant_name = segs.last().unwrap();
        let enum_id = resolve_enum_path(self.hir, self.caller_mod, enum_path)?;
        let layout = self.layouts.enum_layout(&enum_id, self.hir)?;
        let vl = layout
            .variants
            .iter()
            .find(|v| v.name == *variant_name)
            .ok_or_else(|| {
                CraneliftError::Type(format!("variante desconocida '{enum_id}::{variant_name}'"))
            })?;
        if args.len() != vl.fields.len() {
            return Err(CraneliftError::Type(format!(
                "aridad incorrecta en '{enum_id}::{variant_name}': esperados {}, recibidos {}",
                vl.fields.len(),
                args.len()
            )));
        }

        let ptr_ty = self.pointer_type();
        let slot = self.alloc_aggregate_slot(layout.size);
        let base_ptr = self.builder.ins().stack_addr(ptr_ty, slot, 0);
        let tag_val = self.builder.ins().iconst(clif_types::I64, vl.tag);
        self.builder
            .ins()
            .store(MemFlagsData::trusted(), tag_val, base_ptr, 0);

        for (arg, (payload_offset, fty)) in args.iter().zip(&vl.fields) {
            let tv = self.lower_expr(arg, Some(fty.clone()))?;
            self.emit_store_to_slot(base_ptr, 8 + *payload_offset, fty, tv.value)?;
        }

        Ok(TypedValue {
            value: IrValue::Addr {
                ptr: base_ptr,
                size: layout.size,
            },
            ty: IrTy::Enum(enum_id),
        })
    }

    fn lower_match(
        &mut self,
        scrutinee: &HirExpr,
        arms: &[HirMatchArm],
        expected: Option<IrTy>,
        need_value: bool,
    ) -> Result<Option<TypedValue>, CraneliftError> {
        let scrut_tv = self.lower_expr(scrutinee, None)?;
        if arms.is_empty() {
            self.builder.ins().trap(TrapCode::unwrap_user(4));
            self.terminated = true;
            return if need_value {
                let res_ty = expected.unwrap_or(IrTy::Scalar(ScalarTy::I32));
                Ok(Some(self.synthesize_dead_value(res_ty)?))
            } else {
                Ok(None)
            };
        }

        let result_ty = if need_value {
            let empty = HashMap::new();
            Some(
                expected
                    .or_else(|| {
                        self.infer_match_type(scrutinee, arms, &empty)
                            .ok()
                            .flatten()
                    })
                    .unwrap_or(IrTy::Scalar(ScalarTy::I32)),
            )
        } else {
            None
        };

        // Determinar brazos alcanzables (hasta el primer comodín `_`).
        let reachable_count = arms
            .iter()
            .position(|a| matches!(a.pattern.kind, PatternKind::Wildcard))
            .map(|idx| idx + 1)
            .unwrap_or(arms.len());
        let reachable_arms = &arms[..reachable_count];

        let ptr_ty = self.pointer_type();
        let merge_slot_info = match &result_ty {
            Some(ty) if ty.is_aggregate() => {
                let size = self.layouts.aggregate_size(ty, self.hir)?;
                let slot = self.alloc_aggregate_slot(size);
                let ptr = self.builder.ins().stack_addr(ptr_ty, slot, 0);
                Some((ptr, size))
            }
            _ => None,
        };

        let arm_blocks: Vec<Block> = (0..reachable_arms.len())
            .map(|_| self.builder.create_block())
            .collect();
        let fallback_blk = self.builder.create_block();
        let merge_blk = self.builder.create_block();
        if let Some(ty) = &result_ty {
            match ty {
                IrTy::Scalar(s) => {
                    self.builder
                        .append_block_param(merge_blk, s.clif_type(ptr_ty));
                }
                IrTy::Arena => {
                    self.builder.append_block_param(merge_blk, ptr_ty);
                }
                IrTy::Str | IrTy::Slice(_) => {
                    self.builder.append_block_param(merge_blk, ptr_ty);
                    self.builder.append_block_param(merge_blk, clif_types::I64);
                }
                IrTy::Struct(_) | IrTy::Enum(_) => {}
            }
        }

        // Emitir el despacho desde el bloque actual hacia los bloques de cada brazo.
        let mut enum_ctx: Option<(Value, EnumLayout)> = None;
        let mut hit_wildcard = false;

        match &scrut_tv.ty {
            IrTy::Enum(enum_id) => {
                let layout = self.layouts.enum_layout(enum_id, self.hir)?;
                let (scrut_ptr, _) = scrut_tv.value.expect_addr("match enum")?;
                let tag =
                    self.builder
                        .ins()
                        .load(clif_types::I64, MemFlagsData::trusted(), scrut_ptr, 0);

                for (i, arm) in reachable_arms.iter().enumerate() {
                    match &arm.pattern.kind {
                        PatternKind::Wildcard => {
                            self.builder.ins().jump(arm_blocks[i], &[]);
                            hit_wildcard = true;
                            break;
                        }
                        PatternKind::Variant { path, .. } => {
                            if path.len() < 2 {
                                return Err(CraneliftError::Type(
                                    "patrón de variante inválido en match".to_string(),
                                ));
                            }
                            let pat_enum = resolve_enum_path(
                                self.hir,
                                self.caller_mod,
                                &path[..path.len() - 1],
                            )?;
                            if pat_enum != *enum_id {
                                return Err(CraneliftError::Type(format!(
                                    "variante '{}' no pertenece al enum '{enum_id}'",
                                    path.join("::")
                                )));
                            }
                            let variant_name = path.last().unwrap();
                            let vl = layout
                                .variants
                                .iter()
                                .find(|v| v.name == *variant_name)
                                .ok_or_else(|| {
                                    CraneliftError::Type(format!(
                                        "variante desconocida '{enum_id}::{variant_name}'"
                                    ))
                                })?;
                            let is_match = self.builder.ins().icmp_imm_u(IntCC::Equal, tag, vl.tag);
                            let next_chk = self.builder.create_block();
                            self.builder
                                .ins()
                                .brif(is_match, arm_blocks[i], &[], next_chk, &[]);
                            self.builder.switch_to_block(next_chk);
                        }
                        _ => {
                            return Err(CraneliftError::Type(format!(
                                "patrón incompatible con escrutador enum '{enum_id}'"
                            )));
                        }
                    }
                }
                if !hit_wildcard {
                    self.builder.ins().jump(fallback_blk, &[]);
                }
                enum_ctx = Some((scrut_ptr, layout));
            }
            IrTy::Scalar(scrut_scalar) => {
                let scrut_val = scrut_tv.value.expect_scalar("match escalar")?;
                for (i, arm) in reachable_arms.iter().enumerate() {
                    match &arm.pattern.kind {
                        PatternKind::Wildcard => {
                            self.builder.ins().jump(arm_blocks[i], &[]);
                            hit_wildcard = true;
                            break;
                        }
                        PatternKind::BoolLit(b) => {
                            if *scrut_scalar != ScalarTy::Bool {
                                return Err(CraneliftError::Type(format!(
                                    "patrón booleano incompatible con '{}'",
                                    scrut_scalar.name()
                                )));
                            }
                            let lit = self
                                .builder
                                .ins()
                                .iconst(ScalarTy::Bool.clif_type(ptr_ty), i64::from(*b));
                            let is_match = self.builder.ins().icmp(IntCC::Equal, scrut_val, lit);
                            let next_chk = self.builder.create_block();
                            self.builder
                                .ins()
                                .brif(is_match, arm_blocks[i], &[], next_chk, &[]);
                            self.builder.switch_to_block(next_chk);
                        }
                        PatternKind::IntLit(v) => {
                            if !scrut_scalar.is_integer() {
                                return Err(CraneliftError::Type(format!(
                                    "patrón entero incompatible con '{}'",
                                    scrut_scalar.name()
                                )));
                            }
                            if !scrut_scalar.is_signed() && *v < 0 {
                                // Un entero sin signo nunca puede igualar un literal negativo.
                                continue;
                            }
                            let lit = self.emit_int_const(*v, *scrut_scalar)?;
                            let is_match = self.builder.ins().icmp(IntCC::Equal, scrut_val, lit);
                            let next_chk = self.builder.create_block();
                            self.builder
                                .ins()
                                .brif(is_match, arm_blocks[i], &[], next_chk, &[]);
                            self.builder.switch_to_block(next_chk);
                        }
                        PatternKind::Variant { .. } => {
                            return Err(CraneliftError::Type(format!(
                                "patrón de variante incompatible con '{}'",
                                scrut_scalar.name()
                            )));
                        }
                    }
                }
                if !hit_wildcard {
                    self.builder.ins().jump(fallback_blk, &[]);
                }
            }
            other => {
                return Err(CraneliftError::Type(format!(
                    "no se puede hacer 'match' sobre el tipo '{}'",
                    other.name()
                )));
            }
        }

        // Bloque fallback inalcanzable tras verificación de exhaustividad.
        self.builder.switch_to_block(fallback_blk);
        self.builder.ins().trap(TrapCode::unwrap_user(4));

        // Rebajar cada brazo del match.
        let mut any_reached_merge = false;
        for (i, arm) in reachable_arms.iter().enumerate() {
            self.builder.switch_to_block(arm_blocks[i]);
            self.terminated = false;
            self.push_scope();

            if let PatternKind::Variant { path, bindings } = &arm.pattern.kind {
                if let Some((scrut_ptr, layout)) = &enum_ctx {
                    let variant_name = path.last().unwrap();
                    let vl = layout
                        .variants
                        .iter()
                        .find(|v| v.name == *variant_name)
                        .expect("variant validated in dispatch");
                    if bindings.len() != vl.fields.len() {
                        return Err(CraneliftError::Type(format!(
                            "aridad incorrecta en patrón '{}': esperados {}, recibidos {}",
                            path.join("::"),
                            vl.fields.len(),
                            bindings.len()
                        )));
                    }
                    for (binding, (payload_offset, fty)) in bindings.iter().zip(&vl.fields) {
                        if let PatternBindingKind::Ident(b_name) = &binding.kind {
                            let loaded =
                                self.emit_load_from_slot(*scrut_ptr, 8 + *payload_offset, fty)?;
                            let storage = match loaded.value {
                                IrValue::Scalar(v) => {
                                    let clif_ty = match fty {
                                        IrTy::Scalar(s) => s.clif_type(ptr_ty),
                                        IrTy::Arena => ptr_ty,
                                        _ => unreachable!("scalar value has scalar/arena type"),
                                    };
                                    let var = self.builder.declare_var(clif_ty);
                                    self.builder.def_var(var, v);
                                    LocalStorage::Scalar(var)
                                }
                                IrValue::Fat { ptr, len } => {
                                    let pv = self.builder.declare_var(ptr_ty);
                                    let lv = self.builder.declare_var(clif_types::I64);
                                    self.builder.def_var(pv, ptr);
                                    self.builder.def_var(lv, len);
                                    LocalStorage::Fat { ptr: pv, len: lv }
                                }
                                IrValue::Addr { ptr: src_ptr, size } => {
                                    let slot = self.alloc_aggregate_slot(size);
                                    let dst_ptr = self.builder.ins().stack_addr(ptr_ty, slot, 0);
                                    self.emit_copy_words(src_ptr, dst_ptr, size);
                                    LocalStorage::Slot { slot, size }
                                }
                            };
                            self.insert_local(
                                b_name.clone(),
                                Local {
                                    storage,
                                    ty: fty.clone(),
                                    mutable: false,
                                    slice_writable: false,
                                },
                            );
                        }
                    }
                }
            }

            match &arm.body {
                HirMatchArmBody::Block(block) => {
                    self.lower_block(block)?;
                    if !self.terminated {
                        if need_value {
                            return Err(CraneliftError::Type(
                                "brazo de bloque sin retorno en 'match' usado como expresión"
                                    .to_string(),
                            ));
                        }
                        self.builder.ins().jump(merge_blk, &[]);
                        any_reached_merge = true;
                    }
                }
                HirMatchArmBody::Expr(expr) => {
                    if let Some(res_ty) = &result_ty {
                        let tv = self.lower_expr(expr, Some(res_ty.clone()))?;
                        if !self.terminated {
                            any_reached_merge = true;
                            match tv.value {
                                IrValue::Scalar(v) => {
                                    self.builder.ins().jump(merge_blk, &[BlockArg::Value(v)]);
                                }
                                IrValue::Fat { ptr, len } => {
                                    self.builder.ins().jump(
                                        merge_blk,
                                        &[BlockArg::Value(ptr), BlockArg::Value(len)],
                                    );
                                }
                                IrValue::Addr { ptr, size } => {
                                    let (merge_ptr, _) =
                                        merge_slot_info.expect("merge_slot for aggregate match");
                                    self.emit_copy_words(ptr, merge_ptr, size);
                                    self.builder.ins().jump(merge_blk, &[]);
                                }
                            }
                        }
                    } else {
                        self.lower_discarded_expr(expr)?;
                        if !self.terminated {
                            any_reached_merge = true;
                            self.builder.ins().jump(merge_blk, &[]);
                        }
                    }
                }
            }

            self.pop_scope();
        }

        if any_reached_merge {
            self.builder.switch_to_block(merge_blk);
            self.terminated = false;
            if let Some(res_ty) = result_ty {
                let value = match &res_ty {
                    IrTy::Scalar(_) | IrTy::Arena => {
                        IrValue::Scalar(self.builder.block_params(merge_blk)[0])
                    }
                    IrTy::Str | IrTy::Slice(_) => {
                        let params = self.builder.block_params(merge_blk);
                        IrValue::Fat {
                            ptr: params[0],
                            len: params[1],
                        }
                    }
                    IrTy::Struct(_) | IrTy::Enum(_) => {
                        let (merge_ptr, size) =
                            merge_slot_info.expect("merge_slot for aggregate match");
                        IrValue::Addr {
                            ptr: merge_ptr,
                            size,
                        }
                    }
                };
                Ok(Some(TypedValue { value, ty: res_ty }))
            } else {
                Ok(None)
            }
        } else {
            self.builder.switch_to_block(merge_blk);
            self.builder.ins().trap(TrapCode::unwrap_user(4));
            self.terminated = true;
            if let Some(res_ty) = result_ty {
                Ok(Some(self.synthesize_dead_value(res_ty)?))
            } else {
                Ok(None)
            }
        }
    }

    fn synthesize_dead_value(&mut self, ty: IrTy) -> Result<TypedValue, CraneliftError> {
        self.ensure_reachable_block();
        let ptr_ty = self.pointer_type();
        let value = match &ty {
            IrTy::Scalar(s) => IrValue::Scalar(self.builder.ins().iconst(s.clif_type(ptr_ty), 0)),
            IrTy::Arena => IrValue::Scalar(self.builder.ins().iconst(ptr_ty, 0)),
            IrTy::Str | IrTy::Slice(_) => IrValue::Fat {
                ptr: self.builder.ins().iconst(ptr_ty, 0),
                len: self.builder.ins().iconst(clif_types::I64, 0),
            },
            IrTy::Struct(_) | IrTy::Enum(_) => {
                let size = self.layouts.aggregate_size(&ty, self.hir)?;
                let slot = self.alloc_aggregate_slot(size);
                IrValue::Addr {
                    ptr: self.builder.ins().stack_addr(ptr_ty, slot, 0),
                    size,
                }
            }
        };
        Ok(TypedValue { value, ty })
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
            Some(IrTy::Slice(t)) => *t,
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
                        inferred = Some(ty);
                        break;
                    }
                }
                inferred.unwrap_or(IrTy::Scalar(ScalarTy::I64))
            }
        };

        let ptr_ty = self.pointer_type();
        let elem_bytes = slice_elem_stride(&elem_ty, self.hir, ptr_ty)?;
        let align_shift = match &elem_ty {
            IrTy::Scalar(s) => s.clif_type(ptr_ty).bytes().trailing_zeros() as u8,
            IrTy::Arena => ptr_ty.bytes().trailing_zeros() as u8,
            IrTy::Str | IrTy::Slice(_) | IrTy::Struct(_) | IrTy::Enum(_) => 3,
        };

        if elems.is_empty() {
            let slot = self.builder.create_sized_stack_slot(StackSlotData::new(
                StackSlotKind::ExplicitSlot,
                elem_bytes.max(8),
                align_shift,
            ));
            let base_ptr = self.builder.ins().stack_addr(ptr_ty, slot, 0);
            let zero_len = self.builder.ins().iconst(clif_types::I64, 0);
            return Ok(TypedValue {
                value: IrValue::Fat {
                    ptr: base_ptr,
                    len: zero_len,
                },
                ty: IrTy::Slice(Box::new(elem_ty)),
            });
        }

        let total_bytes = elem_bytes
            .checked_mul(elems.len() as u32)
            .ok_or_else(|| CraneliftError::Codegen("desbordamiento de tamaño de array".into()))?;
        let slot = self.builder.create_sized_stack_slot(StackSlotData::new(
            StackSlotKind::ExplicitSlot,
            total_bytes.max(8),
            align_shift,
        ));
        let base_ptr = self.builder.ins().stack_addr(ptr_ty, slot, 0);

        for (idx, elem) in elems.iter().enumerate() {
            let tv = self.lower_expr(elem, Some(elem_ty.clone()))?;
            let offset = (idx as u32) * elem_bytes;
            self.emit_store_slice_elem(base_ptr, offset, &elem_ty, tv.value)?;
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
            ty: IrTy::Slice(Box::new(elem_ty)),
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
        let elem_addr = self.emit_checked_elem_addr(ptr, len, idx_i64, &elem_ty)?;
        self.emit_load_slice_elem(elem_addr, &elem_ty)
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
        elem_ty: &IrTy,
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
        let elem_bytes = i64::from(slice_elem_stride(elem_ty, self.hir, ptr_ty)?);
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
        let expected_scalar = expected.and_then(|t| t.as_scalar());
        match op {
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Mod => {
                let ty = self
                    .infer_type(left)?
                    .or(self.infer_type(right)?)
                    .and_then(|t| t.as_scalar())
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
            BinaryOp::Eq | BinaryOp::Ne => {
                let inferred = self.infer_type(left)?.or(self.infer_type(right)?);
                if let Some(IrTy::Enum(enum_id)) = inferred {
                    let layout = self.layouts.enum_layout(&enum_id, self.hir)?;
                    if !layout.variants.iter().all(|v| v.fields.is_empty()) {
                        return Err(CraneliftError::Type(format!(
                            "no se puede comparar igualdad en enum con payload '{enum_id}'"
                        )));
                    }
                    let l_tv = self.lower_expr(left, Some(IrTy::Enum(enum_id.clone())))?;
                    let r_tv = self.lower_expr(right, Some(IrTy::Enum(enum_id)))?;
                    let (l_ptr, _) = l_tv.value.expect_addr("comparación enum izquierda")?;
                    let (r_ptr, _) = r_tv.value.expect_addr("comparación enum derecha")?;
                    let trusted = MemFlagsData::trusted();
                    let l_tag = self.builder.ins().load(clif_types::I64, trusted, l_ptr, 0);
                    let r_tag = self.builder.ins().load(clif_types::I64, trusted, r_ptr, 0);
                    let cc = if op == BinaryOp::Eq {
                        IntCC::Equal
                    } else {
                        IntCC::NotEqual
                    };
                    let val = self.builder.ins().icmp(cc, l_tag, r_tag);
                    return Ok(TypedValue {
                        value: IrValue::Scalar(val),
                        ty: IrTy::Scalar(ScalarTy::Bool),
                    });
                }

                let operand_ty = inferred
                    .and_then(|t| t.as_scalar())
                    .unwrap_or(ScalarTy::I32);
                let l = self
                    .lower_expr(left, Some(IrTy::Scalar(operand_ty)))?
                    .value
                    .expect_scalar("comparación izquierda")?;
                let r = self
                    .lower_expr(right, Some(IrTy::Scalar(operand_ty)))?
                    .value
                    .expect_scalar("comparación derecha")?;
                let cc = if op == BinaryOp::Eq {
                    IntCC::Equal
                } else {
                    IntCC::NotEqual
                };
                let val = self.builder.ins().icmp(cc, l, r);
                Ok(TypedValue {
                    value: IrValue::Scalar(val),
                    ty: IrTy::Scalar(ScalarTy::Bool),
                })
            }
            BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
                let operand_ty = self
                    .infer_type(left)?
                    .or(self.infer_type(right)?)
                    .and_then(|t| t.as_scalar())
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

            let ptr_ty = self.pointer_type();
            let sret_info = match &sig.ret {
                Some(ret_ty) if ret_ty.is_sret_return() => {
                    let size = if ret_ty.is_aggregate() {
                        self.layouts.aggregate_size(ret_ty, self.hir)?
                    } else {
                        16
                    };
                    let slot = self.alloc_aggregate_slot(size);
                    let ptr = self.builder.ins().stack_addr(ptr_ty, slot, 0);
                    Some((ptr, size, ret_ty.clone()))
                }
                _ => None,
            };

            let mut lowered_args = Vec::with_capacity(args.len() * 2 + 1);
            if let Some((sret_ptr, _, _)) = sret_info {
                lowered_args.push(sret_ptr);
            }
            for (arg, param_ty) in args.iter().zip(&sig.params) {
                let tv = self.lower_expr(arg, Some(param_ty.clone()))?;
                tv.value.push_abi_values(&mut lowered_args);
            }

            let func_ref = self.func_ref_for(func_id);
            let call = self.builder.ins().call(func_ref, &lowered_args);

            if let Some((sret_ptr, size, ret_ty)) = sret_info {
                if ret_ty.is_aggregate() {
                    return Ok(Some(TypedValue {
                        value: IrValue::Addr {
                            ptr: sret_ptr,
                            size,
                        },
                        ty: ret_ty,
                    }));
                }
                let loaded = self.emit_load_from_slot(sret_ptr, 0, &ret_ty)?;
                return Ok(Some(loaded));
            }
            return Ok(sig.ret.map(|ty| TypedValue {
                value: IrValue::Scalar(self.builder.inst_results(call)[0]),
                ty,
            }));
        }

        // 2. Constructores de variantes de enum `Enum::Variant(args...)`.
        if let HirExprKind::Path(segs) = &callee.kind {
            if segs.len() >= 2 {
                return Ok(Some(self.lower_enum_constructor(segs, args)?));
            }
        }

        // 3. Builtins de Blodus (`max`, `min`, `abs`, `len`, y E/S).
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
                let expected_scalar = expected.and_then(|t| t.as_scalar());
                let ty = self
                    .infer_type(&args[0])?
                    .or(self.infer_type(&args[1])?)
                    .and_then(|t| t.as_scalar())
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
                let expected_scalar = expected.and_then(|t| t.as_scalar());
                let ty = self
                    .infer_type(&args[0])?
                    .and_then(|t| t.as_scalar())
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

            // Builtins de asignación en `Arena`.
            if name == "arena_alloc_array" {
                if args.len() != 3 {
                    return Err(CraneliftError::Type(format!(
                        "'arena_alloc_array' espera 3 argumentos, recibidos {}",
                        args.len()
                    )));
                }
                let arena_tv = self.lower_expr(&args[0], Some(IrTy::Arena))?;
                let arena_ptr = arena_tv.value.expect_scalar("arena_alloc_array")?;
                let len_i64 = self.lower_index_as_i64(&args[1])?;
                let elem_ty = match expected {
                    Some(IrTy::Slice(t)) => *t,
                    Some(other) => {
                        return Err(CraneliftError::Type(format!(
                            "'arena_alloc_array' incompatible con tipo esperado '{}'",
                            other.name()
                        )));
                    }
                    None => self
                        .infer_type(&args[2])?
                        .unwrap_or(IrTy::Scalar(ScalarTy::I64)),
                };
                let init_tv = self.lower_expr(&args[2], Some(elem_ty.clone()))?;

                let neg_len = self
                    .builder
                    .ins()
                    .icmp_imm_s(IntCC::SignedLessThan, len_i64, 0);
                self.builder.ins().trapnz(neg_len, TrapCode::unwrap_user(2));

                let ptr_ty = self.pointer_type();
                let elem_bytes = i64::from(slice_elem_stride(&elem_ty, self.hir, ptr_ty)?);
                let max_elems = (i64::MAX - 32) / elem_bytes.max(1);
                let too_many =
                    self.builder
                        .ins()
                        .icmp_imm_s(IntCC::SignedGreaterThan, len_i64, max_elems);
                self.builder
                    .ins()
                    .trapnz(too_many, TrapCode::unwrap_user(3));

                let total_bytes = if elem_bytes == 1 {
                    len_i64
                } else {
                    self.builder.ins().imul_imm_s(len_i64, elem_bytes)
                };
                let dst_ptr = self.emit_arena_alloc(arena_ptr, total_bytes)?;

                let idx_var = self.builder.declare_var(clif_types::I64);
                let zero = self.builder.ins().iconst(clif_types::I64, 0);
                self.builder.def_var(idx_var, zero);

                let loop_hdr = self.builder.create_block();
                let loop_body = self.builder.create_block();
                let loop_done = self.builder.create_block();
                self.builder.ins().jump(loop_hdr, &[]);

                self.builder.switch_to_block(loop_hdr);
                let cur_idx = self.builder.use_var(idx_var);
                let more = self
                    .builder
                    .ins()
                    .icmp(IntCC::SignedLessThan, cur_idx, len_i64);
                self.builder
                    .ins()
                    .brif(more, loop_body, &[], loop_done, &[]);

                self.builder.switch_to_block(loop_body);
                let idx_b = self.builder.use_var(idx_var);
                let idx_ptr = if ptr_ty == clif_types::I64 {
                    idx_b
                } else {
                    self.builder.ins().ireduce(ptr_ty, idx_b)
                };
                let byte_off = if elem_bytes == 1 {
                    idx_ptr
                } else {
                    self.builder.ins().imul_imm_s(idx_ptr, elem_bytes)
                };
                let elem_addr = self.builder.ins().iadd(dst_ptr, byte_off);
                self.emit_store_slice_elem(elem_addr, 0, &elem_ty, init_tv.value)?;
                let next_idx = self.builder.ins().iadd_imm_s(idx_b, 1);
                self.builder.def_var(idx_var, next_idx);
                self.builder.ins().jump(loop_hdr, &[]);

                self.builder.switch_to_block(loop_done);
                return Ok(Some(TypedValue {
                    value: IrValue::Fat {
                        ptr: dst_ptr,
                        len: len_i64,
                    },
                    ty: IrTy::Slice(Box::new(elem_ty)),
                }));
            }

            if name == "arena_clone_str" {
                if args.len() != 2 {
                    return Err(CraneliftError::Type(format!(
                        "'arena_clone_str' espera 2 argumentos, recibidos {}",
                        args.len()
                    )));
                }
                let arena_tv = self.lower_expr(&args[0], Some(IrTy::Arena))?;
                let arena_ptr = arena_tv.value.expect_scalar("arena_clone_str")?;
                let str_tv = self.lower_expr(&args[1], Some(IrTy::Str))?;
                let (src_ptr, src_len) = str_tv.value.expect_fat("arena_clone_str")?;

                let dst_ptr = self.emit_arena_alloc(arena_ptr, src_len)?;
                self.emit_byte_copy(src_ptr, dst_ptr, src_len);
                return Ok(Some(TypedValue {
                    value: IrValue::Fat {
                        ptr: dst_ptr,
                        len: src_len,
                    },
                    ty: IrTy::Str,
                }));
            }

            if name == "arena_concat_str" {
                if args.len() != 3 {
                    return Err(CraneliftError::Type(format!(
                        "'arena_concat_str' espera 3 argumentos, recibidos {}",
                        args.len()
                    )));
                }
                let arena_tv = self.lower_expr(&args[0], Some(IrTy::Arena))?;
                let arena_ptr = arena_tv.value.expect_scalar("arena_concat_str")?;
                let s1_tv = self.lower_expr(&args[1], Some(IrTy::Str))?;
                let (p1, l1) = s1_tv.value.expect_fat("arena_concat_str s1")?;
                let s2_tv = self.lower_expr(&args[2], Some(IrTy::Str))?;
                let (p2, l2) = s2_tv.value.expect_fat("arena_concat_str s2")?;

                let max_total = self.builder.ins().iconst(clif_types::I64, i64::MAX - 32);
                let l1_neg = self.builder.ins().icmp_imm_s(IntCC::SignedLessThan, l1, 0);
                let l2_neg = self.builder.ins().icmp_imm_s(IntCC::SignedLessThan, l2, 0);
                let rem = self.builder.ins().isub(max_total, l1);
                let ovf = self.builder.ins().icmp(IntCC::SignedGreaterThan, l2, rem);
                let bad_len = self.builder.ins().bor(l1_neg, l2_neg);
                let bad_any = self.builder.ins().bor(bad_len, ovf);
                self.builder.ins().trapnz(bad_any, TrapCode::unwrap_user(3));

                let total_len = self.builder.ins().iadd(l1, l2);
                let dst_ptr = self.emit_arena_alloc(arena_ptr, total_len)?;
                self.emit_byte_copy(p1, dst_ptr, l1);
                let ptr_ty = self.pointer_type();
                let l1_ptr = if ptr_ty == clif_types::I64 {
                    l1
                } else {
                    self.builder.ins().ireduce(ptr_ty, l1)
                };
                let dst2 = self.builder.ins().iadd(dst_ptr, l1_ptr);
                self.emit_byte_copy(p2, dst2, l2);
                return Ok(Some(TypedValue {
                    value: IrValue::Fat {
                        ptr: dst_ptr,
                        len: total_len,
                    },
                    ty: IrTy::Str,
                }));
            }

            // 4. Símbolos externos del runtime.
            if !name.starts_with("blodus_arena_") {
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
                        let tv = self.lower_expr(arg, Some(param_ty.clone()))?;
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
            }

            return Err(CraneliftError::Unsupported(format!(
                "función desconocida '{name}'"
            )));
        }

        Err(CraneliftError::Unsupported(
            "llamada no soportada en backend Cranelift".to_string(),
        ))
    }

    fn emit_arena_new(&mut self, cap_i64: Value) -> Result<Value, CraneliftError> {
        let sym = self
            .registry
            .get("blodus_arena_new")
            .cloned()
            .ok_or_else(|| {
                CraneliftError::Codegen("símbolo 'blodus_arena_new' ausente".to_string())
            })?;
        let func_id = self.declare_runtime_symbol(&sym)?;
        let func_ref = self.func_ref_for(func_id);
        let call = self.builder.ins().call(func_ref, &[cap_i64]);
        let ptr = self.builder.inst_results(call)[0];
        let is_null = self.builder.ins().icmp_imm_u(IntCC::Equal, ptr, 0);
        self.builder.ins().trapnz(is_null, TrapCode::unwrap_user(3));
        Ok(ptr)
    }

    fn emit_arena_alloc(
        &mut self,
        arena_ptr: Value,
        size_i64: Value,
    ) -> Result<Value, CraneliftError> {
        let sym = self
            .registry
            .get("blodus_arena_alloc")
            .cloned()
            .ok_or_else(|| {
                CraneliftError::Codegen("símbolo 'blodus_arena_alloc' ausente".to_string())
            })?;
        let func_id = self.declare_runtime_symbol(&sym)?;
        let func_ref = self.func_ref_for(func_id);
        let call = self.builder.ins().call(func_ref, &[arena_ptr, size_i64]);
        let ptr = self.builder.inst_results(call)[0];
        let is_null = self.builder.ins().icmp_imm_u(IntCC::Equal, ptr, 0);
        self.builder.ins().trapnz(is_null, TrapCode::unwrap_user(3));
        Ok(ptr)
    }

    fn emit_arena_free(&mut self, arena_var: Variable) -> Result<(), CraneliftError> {
        let sym = self
            .registry
            .get("blodus_arena_free")
            .cloned()
            .ok_or_else(|| {
                CraneliftError::Codegen("símbolo 'blodus_arena_free' ausente".to_string())
            })?;
        let func_id = self.declare_runtime_symbol(&sym)?;
        let func_ref = self.func_ref_for(func_id);
        let arena_ptr = self.builder.use_var(arena_var);
        self.builder.ins().call(func_ref, &[arena_ptr]);
        Ok(())
    }

    fn emit_free_active_arenas(&mut self) -> Result<(), CraneliftError> {
        let vars: Vec<Variable> = self.arena_stack.iter().copied().rev().collect();
        for var in vars {
            self.emit_arena_free(var)?;
        }
        Ok(())
    }

    fn emit_byte_copy(&mut self, src: Value, dst: Value, len_i64: Value) {
        let ptr_ty = self.pointer_type();
        let trusted = MemFlagsData::trusted();
        let idx_var = self.builder.declare_var(clif_types::I64);
        let zero = self.builder.ins().iconst(clif_types::I64, 0);
        self.builder.def_var(idx_var, zero);

        let loop_hdr = self.builder.create_block();
        let loop_body = self.builder.create_block();
        let done = self.builder.create_block();

        self.builder.ins().jump(loop_hdr, &[]);

        self.builder.switch_to_block(loop_hdr);
        let cur = self.builder.use_var(idx_var);
        let more = self.builder.ins().icmp(IntCC::SignedLessThan, cur, len_i64);
        self.builder.ins().brif(more, loop_body, &[], done, &[]);

        self.builder.switch_to_block(loop_body);
        let cur_b = self.builder.use_var(idx_var);
        let off_ptr = if ptr_ty == clif_types::I64 {
            cur_b
        } else {
            self.builder.ins().ireduce(ptr_ty, cur_b)
        };
        let s_addr = self.builder.ins().iadd(src, off_ptr);
        let d_addr = self.builder.ins().iadd(dst, off_ptr);
        let byte = self.builder.ins().load(clif_types::I8, trusted, s_addr, 0);
        self.builder.ins().store(trusted, byte, d_addr, 0);
        let next = self.builder.ins().iadd_imm_s(cur_b, 1);
        self.builder.def_var(idx_var, next);
        self.builder.ins().jump(loop_hdr, &[]);

        self.builder.switch_to_block(done);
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

fn block_definitely_diverges(block: &HirBlock) -> bool {
    for stmt in &block.stmts {
        match &stmt.kind {
            HirStmtKind::Return(_) => return true,
            HirStmtKind::If {
                then_branch,
                else_branch: Some(els),
                ..
            } => {
                if block_definitely_diverges(then_branch) && block_definitely_diverges(els) {
                    return true;
                }
            }
            HirStmtKind::Arena { body, .. } => {
                if block_definitely_diverges(body) {
                    return true;
                }
            }
            HirStmtKind::Expr(e) => {
                if let HirExprKind::Match { arms, .. } = &e.kind {
                    if !arms.is_empty()
                        && arms.iter().all(|a| match &a.body {
                            HirMatchArmBody::Block(b) => block_definitely_diverges(b),
                            HirMatchArmBody::Expr(_) => false,
                        })
                    {
                        return true;
                    }
                }
            }
            _ => {}
        }
    }
    false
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
        HirExprKind::StructLit { fields, .. } => {
            fields.iter().any(|f| expr_mentions_ident(&f.value, name))
        }
        HirExprKind::Match { scrutinee, arms } => {
            expr_mentions_ident(scrutinee, name)
                || arms.iter().any(|a| match &a.body {
                    HirMatchArmBody::Expr(e) => expr_mentions_ident(e, name),
                    HirMatchArmBody::Block(b) => block_mentions_ident(b, name),
                })
        }
        HirExprKind::IntLit(_)
        | HirExprKind::FloatLit(_)
        | HirExprKind::BoolLit(_)
        | HirExprKind::StringLit(_)
        | HirExprKind::Path(_) => false,
    }
}

fn block_mentions_ident(block: &HirBlock, name: &str) -> bool {
    block.stmts.iter().any(|s| match &s.kind {
        HirStmtKind::Let { value, .. } => expr_mentions_ident(value, name),
        HirStmtKind::Assign { target, value } => {
            expr_mentions_ident(target, name) || expr_mentions_ident(value, name)
        }
        HirStmtKind::If {
            condition,
            then_branch,
            else_branch,
        } => {
            expr_mentions_ident(condition, name)
                || block_mentions_ident(then_branch, name)
                || else_branch
                    .as_ref()
                    .is_some_and(|b| block_mentions_ident(b, name))
        }
        HirStmtKind::While {
            condition, body, ..
        } => expr_mentions_ident(condition, name) || block_mentions_ident(body, name),
        HirStmtKind::For {
            start, end, body, ..
        } => {
            expr_mentions_ident(start, name)
                || expr_mentions_ident(end, name)
                || block_mentions_ident(body, name)
        }
        HirStmtKind::ParallelFor { body, .. } => block_mentions_ident(body, name),
        HirStmtKind::Arena { capacity, body, .. } => {
            capacity
                .as_ref()
                .is_some_and(|c| expr_mentions_ident(c, name))
                || block_mentions_ident(body, name)
        }
        HirStmtKind::Return(Some(e)) | HirStmtKind::Expr(e) => expr_mentions_ident(e, name),
        HirStmtKind::Return(None) => false,
    })
}
