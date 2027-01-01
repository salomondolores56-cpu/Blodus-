//! Ejecución nativa en memoria mediante Cranelift JIT (`cranelift-jit`).

use std::collections::BTreeMap;
use std::fmt;

use blodus_hir::HirModule;
use cranelift_codegen::ir::types as clif_types;
use cranelift_codegen::ir::{AbiParam, InstBuilder, MemFlagsData};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{default_libcall_names, Linkage, Module};

use crate::error::CraneliftError;
use crate::lower::{declare_and_define, CompileMode, DeclaredFn};
use crate::runtime::{register_runtime_symbols, RuntimeRegistry};
use crate::types::ScalarTy;

/// Valor escalar devuelto por una función ejecutada en `JitProgram`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum JitValue {
    Int(i64),
    UInt(u64),
    Bool(bool),
}

impl fmt::Display for JitValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Int(v) => write!(f, "{v}"),
            Self::UInt(v) => write!(f, "{v}"),
            Self::Bool(b) => write!(f, "{b}"),
        }
    }
}

struct JitEntry {
    trampoline: *const u8,
    arity: usize,
    ret: Option<ScalarTy>,
}

/// Módulo compilado en memoria mediante `cranelift-jit` con trampolines ABI-seguros.
pub struct JitProgram {
    module: Option<JITModule>,
    entries: BTreeMap<String, JitEntry>,
}

impl JitProgram {
    /// Compila un `HirModule` en memoria usando los símbolos por defecto del runtime.
    pub fn compile(hir: &HirModule, mode: CompileMode) -> Result<Self, CraneliftError> {
        Self::compile_with_runtime(hir, mode, &RuntimeRegistry::with_default_symbols())
    }

    /// Compila un `HirModule` en memoria registrando los símbolos externos indicados.
    pub fn compile_with_runtime(
        hir: &HirModule,
        mode: CompileMode,
        registry: &RuntimeRegistry,
    ) -> Result<Self, CraneliftError> {
        let mut builder =
            JITBuilder::with_flags(&[("opt_level", "speed")], default_libcall_names())
                .map_err(|e| CraneliftError::Codegen(format!("{e:?}")))?;
        register_runtime_symbols(&mut builder, registry);
        let mut module = JITModule::new(builder);

        let declared = declare_and_define(&mut module, hir, mode, registry, Linkage::Local)?;

        // Generar trampolines `extern "C" fn(*const i64) -> i64` para invocar cualquier
        // firma escalar de forma portable y ABI-segura en System V, Win64 y Apple arm64.
        let mut tramp_ids = Vec::with_capacity(declared.len());
        let mut ctx = module.make_context();
        let mut fb_ctx = FunctionBuilderContext::new();
        for (node_id, decl) in &declared {
            let tramp_id = define_trampoline(&mut module, &mut ctx, &mut fb_ctx, decl)?;
            tramp_ids.push((node_id.as_str().to_string(), tramp_id, decl.sig.clone()));
        }

        module
            .finalize_definitions()
            .map_err(|e| CraneliftError::Codegen(format!("{e:?}")))?;

        let mut entries = BTreeMap::new();
        for (name, tramp_id, sig) in tramp_ids {
            let trampoline = module.get_finalized_function(tramp_id);
            entries.insert(
                name,
                JitEntry {
                    trampoline,
                    arity: sig.params.len(),
                    ret: sig.ret,
                },
            );
        }

        Ok(Self {
            module: Some(module),
            entries,
        })
    }

    /// Invoca una función compilada por su identificador HIR (p.ej. `"sumar"` o `"mod::f"`).
    pub fn call(&self, function: &str, args: &[i64]) -> Result<Option<JitValue>, CraneliftError> {
        let entry = self.entries.get(function).ok_or_else(|| {
            CraneliftError::Unsupported(format!(
                "función '{function}' no encontrada en el programa JIT"
            ))
        })?;
        if args.len() != entry.arity {
            return Err(CraneliftError::Type(format!(
                "aridad incorrecta al invocar '{function}': esperados {}, recibidos {}",
                entry.arity,
                args.len()
            )));
        }

        // SAFETY: `entry.trampoline` apunta a un trampolín recién finalizado dentro de
        // `self.module` (todavía vivo) con firma `extern "C" fn(*const i64) -> i64`, y el
        // trampolín lee exactamente `entry.arity` elementos de `args`.
        let func: extern "C" fn(*const i64) -> i64 = unsafe {
            std::mem::transmute::<*const u8, extern "C" fn(*const i64) -> i64>(entry.trampoline)
        };
        let raw = func(args.as_ptr());

        Ok(entry.ret.map(|ret_ty| match ret_ty {
            ScalarTy::Bool => JitValue::Bool(raw != 0),
            t if t.is_signed() => JitValue::Int(raw),
            _ => JitValue::UInt(raw as u64),
        }))
    }

    /// Ejecuta la función `main()` de nivel superior.
    pub fn run_main(&self) -> Result<Option<JitValue>, CraneliftError> {
        self.call("main", &[])
    }

    /// Devuelve los nombres (`NodeId`) de todas las funciones compiladas en el JIT.
    pub fn function_names(&self) -> impl Iterator<Item = &str> {
        self.entries.keys().map(String::as_str)
    }
}

impl Drop for JitProgram {
    fn drop(&mut self) {
        if let Some(module) = self.module.take() {
            // SAFETY: Ningún puntero de función se expone fuera de `JitProgram` y todos
            // los usos de `entry.trampoline` requieren `&self` mientras `self.module` existe.
            unsafe {
                module.free_memory();
            }
        }
    }
}

/// Compila un `HirModule` en modo programa con Cranelift JIT y ejecuta `main()`.
pub fn run_main_jit(hir: &HirModule) -> Result<Option<JitValue>, CraneliftError> {
    let program = JitProgram::compile(hir, CompileMode::Program)?;
    program.run_main()
}

fn define_trampoline(
    module: &mut JITModule,
    ctx: &mut cranelift_codegen::Context,
    fb_ctx: &mut FunctionBuilderContext,
    decl: &DeclaredFn,
) -> Result<cranelift_module::FuncId, CraneliftError> {
    let ptr_ty = module.target_config().pointer_type();
    let mut sig = module.make_signature();
    sig.params.push(AbiParam::new(ptr_ty));
    sig.returns.push(AbiParam::new(clif_types::I64));

    let tramp_name = format!("__blodus_tramp_{}", decl.symbol);
    let tramp_id = module
        .declare_function(&tramp_name, Linkage::Local, &sig)
        .map_err(|e| CraneliftError::Codegen(format!("{e:?}")))?;

    ctx.func.signature = sig;
    {
        let mut builder = FunctionBuilder::new(&mut ctx.func, fb_ctx);
        let entry = builder.create_block();
        builder.append_block_params_for_function_params(entry);
        builder.switch_to_block(entry);

        let args_ptr = builder.block_params(entry)[0];
        let trusted = MemFlagsData::trusted();
        let mut call_args = Vec::with_capacity(decl.sig.params.len());
        for (i, param_ty) in decl.sig.params.iter().enumerate() {
            let offset = (i * 8) as i32;
            let loaded = builder
                .ins()
                .load(clif_types::I64, trusted, args_ptr, offset);
            let target_ty = param_ty.clif_type(ptr_ty);
            let coerced = if target_ty == clif_types::I64 {
                loaded
            } else {
                builder.ins().ireduce(target_ty, loaded)
            };
            call_args.push(coerced);
        }

        let user_ref = module.declare_func_in_func(decl.func_id, builder.func);
        let call = builder.ins().call(user_ref, &call_args);

        let ret_val = match decl.sig.ret {
            None => builder.ins().iconst(clif_types::I64, 0),
            Some(ret_ty) => {
                let raw = builder.inst_results(call)[0];
                let raw_clif = ret_ty.clif_type(ptr_ty);
                if raw_clif == clif_types::I64 {
                    raw
                } else if ret_ty.is_signed() {
                    builder.ins().sextend(clif_types::I64, raw)
                } else {
                    builder.ins().uextend(clif_types::I64, raw)
                }
            }
        };

        builder.ins().return_(&[ret_val]);
        builder.seal_all_blocks();
        builder.finalize(module.target_config());
    }

    module
        .define_function(tramp_id, ctx)
        .map_err(|e| CraneliftError::Codegen(format!("{e:?}")))?;
    module.clear_context(ctx);
    Ok(tramp_id)
}
