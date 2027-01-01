//! Registro extensible de símbolos externos del runtime (I/O y helpers nativos).
//!
//! # EXTENSION POINT (Parte 2): símbolos externos del runtime
//!
//! Este módulo centraliza la conexión entre llamadas en Blodus a funciones de runtime
//! (como `print_int`, `print_str`, asignadores o helpers de I/O) y ambos modos de ejecución:
//!
//! - **(a) Ejecución JIT (`cranelift-jit`):** cada `RuntimeSymbol` puede proporcionar una
//!   función host `extern "C"` en `jit_address`. `register_runtime_symbols` la registra en el
//!   `JITBuilder` mediante `builder.symbol(name, addr)`. Para facilitar pruebas unitarias y la
//!   salida JSON de `blodusc`, se recomienda que las funciones de impresión host escriban en un
//!   buffer thread-local que la CLI vuelque después a su escritor `out`.
//! - **(b) Emisión AOT (`cranelift-object`):** el símbolo se declara con `Linkage::Import` y
//!   lo resuelve el enlazador nativo. Por tanto, en AOT debe corresponder a una función estándar
//!   de libc (p.ej. `puts`, `putchar`) o a un helper emitido en Cranelift IR (véase
//!   `aot::define_c_entry_point` como referencia real de helper IR que invoca libc).
//! - **(c) Lowering (`lower.rs`):** cuando una llamada no coincide con una función de usuario
//!   ni con un builtin aritmético (`max`/`min`/`abs`), el lowerer consulta
//!   `RuntimeRegistry::get` y declara la función de forma perezosa con
//!   `module.declare_function(sym.name, Linkage::Import, &sig)`.

use cranelift_codegen::ir::{AbiParam, Signature};
use cranelift_jit::JITBuilder;
use cranelift_module::Module;

use crate::types::ScalarTy;

/// Descripción de una función externa expuesta por el runtime al código compilado.
#[derive(Debug, Clone)]
pub struct RuntimeSymbol {
    /// Nombre enlazable del símbolo (y nombre usado por el lowerer si no hay otra función).
    pub name: &'static str,
    /// Tipos escalares de los parámetros en orden ABI.
    pub params: Vec<ScalarTy>,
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

    /// Crea el registro con los símbolos estándar del runtime.
    ///
    /// En la Parte 1 permanece vacío; en la Parte 2 aquí se deben registrar funciones
    /// de I/O de la librería estándar (`print_int`, `print_str`, etc.).
    pub fn with_default_symbols() -> Self {
        Self::new()
    }

    /// Registra un símbolo externo (si ya existe uno con el mismo nombre, lo reemplaza).
    pub fn register(&mut self, symbol: RuntimeSymbol) {
        if let Some(existing) = self.symbols.iter_mut().find(|s| s.name == symbol.name) {
            *existing = symbol;
        } else {
            self.symbols.push(symbol);
        }
    }

    /// Busca un símbolo registrado por nombre.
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
            builder.symbol(sym.name, addr);
        }
    }
}

/// Construye la firma Cranelift (`Signature`) correspondiente a un `RuntimeSymbol`.
pub(crate) fn runtime_signature<M: Module>(module: &M, sym: &RuntimeSymbol) -> Signature {
    let ptr_ty = module.target_config().pointer_type();
    let mut sig = module.make_signature();
    for param in &sym.params {
        sig.params.push(AbiParam::new(param.clif_type(ptr_ty)));
    }
    if let Some(ret) = sym.ret {
        sig.returns.push(AbiParam::new(ret.clif_type(ptr_ty)));
    }
    sig
}
