//! Registro extensible de símbolos externos del runtime (I/O y helpers nativos).

use cranelift_codegen::ir::{AbiParam, Signature};
use cranelift_jit::JITBuilder;
use cranelift_module::Module;

use crate::jit::{
    blodus_rt_arena_alloc, blodus_rt_arena_free, blodus_rt_arena_new, blodus_rt_print_int,
    blodus_rt_print_str, blodus_rt_println, blodus_rt_println_int,
};
use crate::types::{IrTy, ScalarTy};

/// Descripción de una función externa expuesta por el runtime al código compilado.
#[derive(Debug, Clone)]
pub struct RuntimeSymbol {
    /// Nombre invocable desde Blodus (p.ej. `"print_int"`, `"println"`).
    pub name: &'static str,
    /// Nombre enlazable interno para evitar colisiones con libc en AOT (p.ej. `"blodus_rt_print_int"`).
    pub symbol: &'static str,
    /// Tipos IR de los parámetros en orden lógico (`Str`/`Slice` expanden a `(ptr, len)` en ABI).
    pub params: Vec<IrTy>,
    /// Tipo escalar de retorno, o `None` para funciones `unit`.
    pub ret: Option<ScalarTy>,
    /// Dirección de la implementación host `extern "C"` para el modo JIT.
    pub jit_address: Option<*const u8>,
}

/// Tabla ordenada de símbolos externos del runtime disponibles para el backend Cranelift.
#[derive(Debug, Clone, Default)]
pub struct RuntimeRegistry {
    symbols: Vec<RuntimeSymbol>,
}

impl RuntimeRegistry {
    /// Crea un registro vacío sin símbolos externos.
    pub fn new() -> Self {
        Self::default()
    }

    /// Crea el registro con los símbolos estándar de E/S del runtime (`print_int`, `println_int`,
    /// `print_str`, `println`).
    pub fn with_default_symbols() -> Self {
        let mut reg = Self::new();
        reg.register(RuntimeSymbol {
            name: "print_int",
            symbol: "blodus_rt_print_int",
            params: vec![IrTy::Scalar(ScalarTy::I64)],
            ret: None,
            jit_address: Some(blodus_rt_print_int as *const u8),
        });
        reg.register(RuntimeSymbol {
            name: "println_int",
            symbol: "blodus_rt_println_int",
            params: vec![IrTy::Scalar(ScalarTy::I64)],
            ret: None,
            jit_address: Some(blodus_rt_println_int as *const u8),
        });
        reg.register(RuntimeSymbol {
            name: "print_str",
            symbol: "blodus_rt_print_str",
            params: vec![IrTy::Str],
            ret: None,
            jit_address: Some(blodus_rt_print_str as *const u8),
        });
        reg.register(RuntimeSymbol {
            name: "println",
            symbol: "blodus_rt_println",
            params: vec![IrTy::Str],
            ret: None,
            jit_address: Some(blodus_rt_println as *const u8),
        });
        reg.register(RuntimeSymbol {
            name: "blodus_arena_new",
            symbol: "blodus_rt_arena_new",
            params: vec![IrTy::Scalar(ScalarTy::I64)],
            ret: Some(ScalarTy::Usize),
            jit_address: Some(blodus_rt_arena_new as *const u8),
        });
        reg.register(RuntimeSymbol {
            name: "blodus_arena_alloc",
            symbol: "blodus_rt_arena_alloc",
            params: vec![IrTy::Arena, IrTy::Scalar(ScalarTy::I64)],
            ret: Some(ScalarTy::Usize),
            jit_address: Some(blodus_rt_arena_alloc as *const u8),
        });
        reg.register(RuntimeSymbol {
            name: "blodus_arena_free",
            symbol: "blodus_rt_arena_free",
            params: vec![IrTy::Arena],
            ret: None,
            jit_address: Some(blodus_rt_arena_free as *const u8),
        });
        reg
    }

    /// Registra un símbolo externo (si ya existe uno con el mismo nombre, lo reemplaza).
    pub fn register(&mut self, symbol: RuntimeSymbol) {
        if let Some(existing) = self.symbols.iter_mut().find(|s| s.name == symbol.name) {
            *existing = symbol;
        } else {
            self.symbols.push(symbol);
        }
    }

    /// Busca un símbolo registrado por su nombre en Blodus.
    pub fn get(&self, name: &str) -> Option<&RuntimeSymbol> {
        self.symbols.iter().find(|s| s.name == name)
    }

    /// Itera sobre todos los símbolos registrados en orden de inserción.
    pub fn iter(&self) -> impl Iterator<Item = &RuntimeSymbol> {
        self.symbols.iter()
    }
}

/// Registra en un `JITBuilder` todos los símbolos del `RuntimeRegistry` que tengan
/// dirección host (`jit_address`).
pub fn register_runtime_symbols(builder: &mut JITBuilder, registry: &RuntimeRegistry) {
    for sym in registry.iter() {
        if let Some(addr) = sym.jit_address {
            builder.symbol(sym.symbol, addr);
        }
    }
}

/// Construye la firma Cranelift (`Signature`) correspondiente a un `RuntimeSymbol`.
pub(crate) fn runtime_signature<M: Module>(module: &M, sym: &RuntimeSymbol) -> Signature {
    let ptr_ty = module.target_config().pointer_type();
    let mut sig = module.make_signature();
    for param in &sym.params {
        param.push_abi_params(ptr_ty, &mut sig.params);
    }
    if let Some(ret) = sym.ret {
        sig.returns.push(AbiParam::new(ret.clif_type(ptr_ty)));
    }
    sig
}
