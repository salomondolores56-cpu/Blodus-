//! Ejecución nativa en memoria mediante Cranelift JIT (`cranelift-jit`).

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::fmt;
use std::fmt::Write as _;

use blodus_hir::HirModule;
use cranelift_codegen::ir::types as clif_types;
use cranelift_codegen::ir::{AbiParam, InstBuilder, MemFlagsData};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{default_libcall_names, Linkage, Module};

use crate::error::CraneliftError;
use crate::lower::{declare_and_define, CompileMode, DeclaredFn};
use crate::runtime::{register_runtime_symbols, RuntimeRegistry};
use crate::types::{IrTy, ScalarTy};

thread_local! {
    static JIT_STDOUT: RefCell<String> = const { RefCell::new(String::new()) };
}

struct StdoutResetGuard;

impl Drop for StdoutResetGuard {
    fn drop(&mut self) {
        JIT_STDOUT.with(|buf| buf.borrow_mut().clear());
    }
}

pub(crate) extern "C" fn blodus_rt_print_int(val: i64) {
    JIT_STDOUT.with(|buf| {
        let _ = write!(buf.borrow_mut(), "{val}");
    });
}

pub(crate) extern "C" fn blodus_rt_println_int(val: i64) {
    JIT_STDOUT.with(|buf| {
        let _ = writeln!(buf.borrow_mut(), "{val}");
    });
}

pub(crate) extern "C" fn blodus_rt_print_str(ptr: *const u8, len: i64) {
    append_str_from_raw(ptr, len, false);
}

pub(crate) extern "C" fn blodus_rt_println(ptr: *const u8, len: i64) {
    append_str_from_raw(ptr, len, true);
}

fn append_str_from_raw(ptr: *const u8, len: i64, newline: bool) {
    JIT_STDOUT.with(|buf| {
        let mut out = buf.borrow_mut();
        if len > 0 && !ptr.is_null() {
            // SAFETY: El código compilado por Cranelift pasa punteros válidos de datos
            // estáticos en módulo o slices válidos con longitud `len` en bytes.
            let bytes = unsafe { std::slice::from_raw_parts(ptr, len as usize) };
            match std::str::from_utf8(bytes) {
                Ok(s) => out.push_str(s),
                Err(_) => out.push_str(&String::from_utf8_lossy(bytes)),
            }
        }
        if newline {
            out.push('\n');
        }
    });
}

struct JitArena {
    chunks: Vec<Vec<u64>>,
    default_words: usize,
    used_words: usize,
}

pub(crate) extern "C" fn blodus_rt_arena_new(initial_cap: i64) -> *mut u8 {
    let cap_bytes = if initial_cap <= 0 {
        4096usize
    } else {
        (initial_cap as usize).saturating_add(7) & !7
    };
    let default_words = (cap_bytes / 8).max(1);
    let mut first_chunk = Vec::new();
    if first_chunk.try_reserve_exact(default_words).is_err() {
        return std::ptr::null_mut();
    }
    first_chunk.resize(default_words, 0);
    let arena = Box::new(JitArena {
        chunks: vec![first_chunk],
        default_words,
        used_words: 0,
    });
    Box::into_raw(arena) as *mut u8
}

pub(crate) extern "C" fn blodus_rt_arena_alloc(arena: *mut u8, size: i64) -> *mut u8 {
    if arena.is_null() || size < 0 {
        return std::ptr::null_mut();
    }
    let words = ((size as usize).saturating_add(7) / 8).max(1);
    // SAFETY: `arena` es un puntero válido retornado por `blodus_rt_arena_new` que
    // permanece vivo y exclusivo en el hilo de ejecución JIT hasta `blodus_rt_arena_free`.
    let arena_ref = unsafe { &mut *(arena as *mut JitArena) };
    if let Some(cur) = arena_ref.chunks.last_mut() {
        if let Some(new_used) = arena_ref.used_words.checked_add(words) {
            if new_used <= cur.len() {
                // SAFETY: `arena_ref.used_words < cur.len()` y la reserva no supera `cur.len()`.
                let ptr = unsafe { cur.as_mut_ptr().add(arena_ref.used_words) } as *mut u8;
                arena_ref.used_words = new_used;
                return ptr;
            }
        }
    }
    let next_words = arena_ref.default_words.max(words);
    let mut next_chunk = Vec::new();
    if next_chunk.try_reserve_exact(next_words).is_err() {
        return std::ptr::null_mut();
    }
    next_chunk.resize(next_words, 0);
    let ptr = next_chunk.as_mut_ptr() as *mut u8;
    arena_ref.chunks.push(next_chunk);
    arena_ref.used_words = words;
    ptr
}

pub(crate) extern "C" fn blodus_rt_arena_free(arena: *mut u8) {
    if !arena.is_null() {
        // SAFETY: `arena` fue creado mediante `Box::into_raw` en `blodus_rt_arena_new`
        // y se libera exactamente una vez al salir del bloque `arena` o en `return`.
        unsafe {
            drop(Box::from_raw(arena as *mut JitArena));
        }
    }
}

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
    trampoline: Option<*const u8>,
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

        let lowered = declare_and_define(
            &mut module,
            hir,
            mode,
            registry,
            Linkage::Local,
            Linkage::Import,
        )?;

        // Generar trampolines `extern "C" fn(*const i64) -> i64` para invocar firmas
        // escalares/slice de forma portable y ABI-segura en System V, Win64 y Apple arm64.
        // Las funciones auxiliares con agregados (`struct`/`enum`) o retornos no escalares
        // omiten el trampolín directo y son invocables desde `main()` dentro del módulo JIT.
        let mut tramp_ids = Vec::with_capacity(lowered.declared.len());
        let mut ctx = module.make_context();
        let mut fb_ctx = FunctionBuilderContext::new();
        for (node_id, decl) in &lowered.declared {
            let tramp = define_trampoline(&mut module, &mut ctx, &mut fb_ctx, decl)?;
            let ret_scalar = decl.sig.ret.as_ref().and_then(IrTy::as_scalar);
            tramp_ids.push((node_id.as_str().to_string(), tramp, ret_scalar));
        }

        module
            .finalize_definitions()
            .map_err(|e| CraneliftError::Codegen(format!("{e:?}")))?;

        let mut entries = BTreeMap::new();
        for (name, tramp, ret) in tramp_ids {
            let (trampoline, arity) = match tramp {
                Some((tramp_id, abi_arity)) => {
                    (Some(module.get_finalized_function(tramp_id)), abi_arity)
                }
                None => (None, 0),
            };
            entries.insert(
                name,
                JitEntry {
                    trampoline,
                    arity,
                    ret,
                },
            );
        }

        Ok(Self {
            module: Some(module),
            entries,
        })
    }

    /// Invoca una función compilada por su identificador HIR y descarta stdout capturado.
    pub fn call(&self, function: &str, args: &[i64]) -> Result<Option<JitValue>, CraneliftError> {
        let (val, _) = self.call_with_stdout(function, args)?;
        Ok(val)
    }

    /// Invoca una función compilada por su identificador HIR capturando la salida estándar
    /// emitida mediante `print_int`/`println_int`/`print_str`/`println`.
    pub fn call_with_stdout(
        &self,
        function: &str,
        args: &[i64],
    ) -> Result<(Option<JitValue>, String), CraneliftError> {
        let entry = self.entries.get(function).ok_or_else(|| {
            CraneliftError::Unsupported(format!(
                "función '{function}' no encontrada en el programa JIT"
            ))
        })?;
        let Some(trampoline) = entry.trampoline else {
            return Err(CraneliftError::Unsupported(format!(
                "invocación directa JIT a '{function}' con parámetros o retorno agregado no soportada"
            )));
        };
        if args.len() != entry.arity {
            return Err(CraneliftError::Type(format!(
                "aridad incorrecta al invocar '{function}': esperados {}, recibidos {}",
                entry.arity,
                args.len()
            )));
        }

        JIT_STDOUT.with(|buf| buf.borrow_mut().clear());
        let _guard = StdoutResetGuard;

        // SAFETY: `trampoline` apunta a un trampolín recién finalizado dentro de
        // `self.module` (todavía vivo) con firma `extern "C" fn(*const i64) -> i64`, y el
        // trampolín lee exactamente `entry.arity` elementos de `args`.
        let func: extern "C" fn(*const i64) -> i64 = unsafe {
            std::mem::transmute::<*const u8, extern "C" fn(*const i64) -> i64>(trampoline)
        };
        let raw = func(args.as_ptr());

        let stdout = JIT_STDOUT.with(|buf| std::mem::take(&mut *buf.borrow_mut()));
        let val = entry.ret.map(|ret_ty| match ret_ty {
            ScalarTy::Bool => JitValue::Bool(raw != 0),
            t if t.is_signed() => JitValue::Int(raw),
            _ => JitValue::UInt(raw as u64),
        });

        Ok((val, stdout))
    }

    /// Ejecuta la función `main()` de nivel superior.
    pub fn run_main(&self) -> Result<Option<JitValue>, CraneliftError> {
        self.call("main", &[])
    }

    /// Ejecuta `main()` y devuelve su valor de retorno junto con la salida estándar capturada.
    pub fn run_main_with_stdout(&self) -> Result<(Option<JitValue>, String), CraneliftError> {
        self.call_with_stdout("main", &[])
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

/// Compila un `HirModule` en modo programa con Cranelift JIT, ejecuta `main()` y devuelve
/// su valor de retorno junto con la salida estándar capturada.
pub fn run_main_jit_with_stdout(
    hir: &HirModule,
) -> Result<(Option<JitValue>, String), CraneliftError> {
    let program = JitProgram::compile(hir, CompileMode::Program)?;
    program.run_main_with_stdout()
}

fn define_trampoline(
    module: &mut JITModule,
    ctx: &mut cranelift_codegen::Context,
    fb_ctx: &mut FunctionBuilderContext,
    decl: &DeclaredFn,
) -> Result<Option<(cranelift_module::FuncId, usize)>, CraneliftError> {
    if decl.sig.ret.as_ref().is_some_and(|t| !t.is_scalar())
        || decl
            .sig
            .params
            .iter()
            .any(|p| p.is_aggregate() || matches!(p, IrTy::Arena))
    {
        return Ok(None);
    }

    let ptr_ty = module.target_config().pointer_type();
    let mut sig = module.make_signature();
    sig.params.push(AbiParam::new(ptr_ty));
    sig.returns.push(AbiParam::new(clif_types::I64));

    let tramp_name = format!("__blodus_tramp_{}", decl.symbol);
    let tramp_id = module
        .declare_function(&tramp_name, Linkage::Local, &sig)
        .map_err(|e| CraneliftError::Codegen(format!("{e:?}")))?;

    let mut abi_arity = 0usize;
    ctx.func.signature = sig;
    {
        let mut builder = FunctionBuilder::new(&mut ctx.func, fb_ctx);
        let entry = builder.create_block();
        builder.append_block_params_for_function_params(entry);
        builder.switch_to_block(entry);

        let args_ptr = builder.block_params(entry)[0];
        let trusted = MemFlagsData::trusted();
        let mut call_args = Vec::new();
        for param_ty in &decl.sig.params {
            match param_ty {
                IrTy::Scalar(scalar) => {
                    let offset = (abi_arity * 8) as i32;
                    abi_arity += 1;
                    let loaded = builder
                        .ins()
                        .load(clif_types::I64, trusted, args_ptr, offset);
                    let target_ty = scalar.clif_type(ptr_ty);
                    let coerced = if target_ty == clif_types::I64 {
                        loaded
                    } else {
                        builder.ins().ireduce(target_ty, loaded)
                    };
                    call_args.push(coerced);
                }
                IrTy::Str | IrTy::Slice(_) => {
                    let ptr_offset = (abi_arity * 8) as i32;
                    let len_offset = ((abi_arity + 1) * 8) as i32;
                    abi_arity += 2;
                    let loaded_ptr =
                        builder
                            .ins()
                            .load(clif_types::I64, trusted, args_ptr, ptr_offset);
                    let coerced_ptr = if ptr_ty == clif_types::I64 {
                        loaded_ptr
                    } else {
                        builder.ins().ireduce(ptr_ty, loaded_ptr)
                    };
                    let loaded_len =
                        builder
                            .ins()
                            .load(clif_types::I64, trusted, args_ptr, len_offset);
                    call_args.push(coerced_ptr);
                    call_args.push(loaded_len);
                }
                IrTy::Struct(_)
                | IrTy::Enum(_)
                | IrTy::Option(_)
                | IrTy::Result(_, _)
                | IrTy::Arena => {
                    unreachable!("los parámetros agregados o Arena omiten el trampolín directo")
                }
            }
        }

        let user_ref = module.declare_func_in_func(decl.func_id, builder.func);
        let call = builder.ins().call(user_ref, &call_args);

        let ret_val = match decl.sig.ret.as_ref().and_then(IrTy::as_scalar) {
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
    Ok(Some((tramp_id, abi_arity)))
}
