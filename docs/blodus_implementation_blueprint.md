# Manual de Implementación, Algoritmos y Ecuaciones de Blodus (Blueprint Técnico)

**Relación con RFC-0001:** Este documento complementa a `blodus_architecture_spec.md`. Mientras el RFC define la visión y arquitectura, este manual entrega al agente de IA las **especificaciones exactas, gramática, ecuaciones matemáticas, estructuras de datos, firmas de funciones en Rust y protocolos de prueba** para programar `blodusc` sin ambigüedades.

---

## 1. Estructura Exacta del Workspace (Fase 0 en Rust)

El proyecto debe inicializarse como un **Cargo Workspace** modular. Ningún crate debe acoplarse directamente a llamadas de un solo sistema operativo fuera de `blodus-pal`.

```text
blodus/
├── Cargo.toml                           # Workspace root
├── LICENSE                              # Dual MIT / Apache-2.0
├── docs/
│   ├── blodus_architecture_spec.md
│   └── blodus_implementation_blueprint.md
├── .github/workflows/
│   └── ci.yml                           # Matriz obligatoria: windows-latest, ubuntu-latest, macos-latest
└── crates/
    ├── blodus-ast/                      # Estructuras del AST, Spans y diagnósticos JSON
    ├── blodus-lexer/                    # Tokenizador determinista
    ├── blodus-parser/                   # Parser recursivo descendente + recuperación de errores
    ├── blodus-hir/                      # Representación Intermedia de Alto Nivel (desugared)
    ├── blodus-smg/                      # Grafo de Memoria Semántica (BLAKE3 + Context Slicing)
    ├── blodus-verifier/                 # Motor Rattle (Cálculo WP + integración SMT Z3)
    ├── blodus-pal/                      # Platform Abstraction Layer (Windows, Linux, macOS)
    ├── blodus-runtime/                  # ECS SoA, Zero-Load mmap y Hot-Patching RCU
    ├── blodus-codegen-rust/             # Backend MVP (transpilador Blodus -> Rust)
    └── blodus-cli/                      # Binario ejecutable `blodusc`
```

---

## 2. Gramática Formal (EBNF) del Núcleo Mínimo

El parser de la Fase 1 debe implementar exactamente este subconjunto formal:

```ebnf
Program         ::= { Item } ;
Item            ::= FnDecl | TypeDecl | ComponentDecl | SystemDecl | HotModuleDecl ;

TypeDecl        ::= "type" Ident "=" BaseType [ "where" Expr ] ";" ;
ComponentDecl   ::= "component" Ident "{" [ FieldList ] "}" ;
HotModuleDecl   ::= "hot_module" Ident "{" { Item } "}" ;

FnDecl          ::= "fn" Ident "(" [ ParamList ] ")" [ "->" Type ]
                    EffectsClause
                    { ContractClause }
                    Block ;

SystemDecl      ::= "system" Ident "(" [ ParamList ] "," "query" ":" "[" QueryList "]" ")"
                    EffectsClause
                    { ContractClause }
                    Block ;

EffectsClause   ::= "uses" "(" ( "none" | Ident { "," Ident } ) ")" ;
ContractClause  ::= ( "requires" | "ensures" | "invariant" | "decreases" ) Expr ;

QueryList       ::= QueryItem { "," QueryItem } ;
QueryItem       ::= ( "read" | "write" ) Ident ;

Block           ::= "{" { Stmt } "}" ;
Stmt            ::= LetStmt | AssignStmt | IfStmt | ParallelForStmt | ReturnStmt | Expr ";" ;
ParallelForStmt ::= "parallel" "for" Ident "in" Ident Block ;
```

---

## 3. Ecuaciones y Algoritmos Matemáticos Fundamentales

### 3.1. Grafo de Memoria Semántica (SMG) y Ahorro de Tokens

Para evitar recompilar y reenviar código intacto a los agentes de IA, cada nodo $v$ en el Grafo Dirigido Acíclico (DAG) del HIR tiene un hash criptográfico determinista calculado con BLAKE3:

$$H(v) = \text{BLAKE3}\left( \text{Norm}(v_{\text{body}}) \parallel \text{Sig}(v) \parallel \text{Contract}(v) \parallel \bigoplus_{u \in \text{Dep}(v)} H_{\text{interface}}(u) \right)$$

Donde:

- $\text{Norm}(v_{\text{body}})$ es el HIR serializado sin comentarios ni espacios en blanco.
- $H_{\text{interface}}(u) = \text{BLAKE3}(\text{Sig}(u) \parallel \text{Contract}(u))$ es el hash únicamente de la firma y los contratos de la dependencia $u$, ignorando su implementación interna.

**Propiedad de Aislamiento:** Si cambia el cuerpo de $u$ pero su contrato no cambia, entonces $H_{\text{interface}}(u)$ permanece constante y $v$ no se invalida ni se reverifica.

**Algoritmo de Context Slicing (`blodusc slice <node_id>`):** Dado un nodo modificado $v$, el contexto mínimo $S(v)$ exportado al LLM se define como:

$$S(v) = \{ v_{\text{full}} \} \cup \{ u_{\text{sig+contract}} \mid u \in \text{Dep}(v) \cup \text{Callers}(v) \}$$

### 3.2. Verificación Formal (Motor Rattle / Cálculo de Precondición Más Débil)

El verificador traduce cada función con precondición $P$ (`requires`), cuerpo $S$ y postcondición $Q$ (`ensures`) a una **Obligación de Prueba (Verification Condition - VC)** mediante el cálculo de Precondición Más Débil ($\text{wp}$):

1. **Asignación:**
   $$\text{wp}(x := e, Q) = Q[x \mapsto e]$$
2. **Secuencia:**
   $$\text{wp}(S_1; S_2, Q) = \text{wp}(S_1, \text{wp}(S_2, Q))$$
3. **Condicional:**
   $$\text{wp}(\text{if } b \text{ then } S_1 \text{ else } S_2, Q) = (b \implies \text{wp}(S_1, Q)) \land (\neg b \implies \text{wp}(S_2, Q))$$
4. **Obligación de Prueba Final:**
   $$\text{VC}(P, S, Q) \equiv \forall \vec{x},\; (P(\vec{x}) \implies \text{wp}(S, Q))$$

Para demostrar $\text{VC}$ usando el solver SMT (Z3), el compilador verifica la insatisfacibilidad de su negación:

$$\text{CheckSMT}(\neg \text{VC}) = \text{UNSAT} \iff \text{Código Matemáticamente Válido}$$

Si Z3 devuelve `SAT`, el modelo retornado es un **contraejemplo concreto** (valores exactos de entrada que rompen el contrato) y se devuelve en el diagnóstico JSON.

### 3.3. Simulación Masiva: Memoria Contigua (SoA) e Índices Generacionales

Para simular $N \ge 10^6$ entidades sin fallos de caché ni punteros colgantes:

- **Alineación a Línea de Caché (64 bytes para SIMD/AVX-512/NEON):** Para un arreglo de $N$ elementos de tamaño $s$ bytes, el desplazamiento alineado en la arena de memoria es:
  $$\text{AlignedSize}(N, s) = \left\lceil \frac{N \cdot s}{64} \right\rceil \times 64$$
- **Identificador de Entidad Generacional (64 bits):** Empaquetado en un entero `u64` para detectar accesos a entidades destruidas en tiempo $O(1)$:
  $$\text{EntityID} = (\text{generation} \ll 32) \mid \text{index}$$
  Donde $\text{index} \in [0, 2^{32}-1]$ y $\text{generation} \in [0, 2^{32}-1]$.
- **Punteros Relativos para Arranque Zero-Load (`mmap`):** Ninguna estructura persistente guarda direcciones virtuales absolutas. Toda referencia interna almacena un desplazamiento relativo $\Delta \in \mathbb{Z}_{64}$ respecto a la dirección base $B$ asignada por el sistema operativo:
  $$\text{Ptr}_{\text{virtual}} = B + \Delta$$

### 3.4. Hot-Patching Seguro (RCU basado en Épocas)

Para inyectar contramedidas defensivas en caliente sin detener hilos de red:

1. Cada hilo lector registra su época actual $e_t$ al entrar en la sección crítica.
2. El compilador carga el nuevo código verificado $M_{\text{new}}$ y realiza un intercambio atómico de puntero (`AtomicPtr::swap` con orden `Ordering::Release`).
3. El módulo antiguo $M_{\text{old}}$ se libera únicamente cuando la época global $E$ supera la época de todos los hilos activos:
   $$\forall t \in \text{Threads}_{\text{active}},\; e_t > e_{\text{retire}}(M_{\text{old}})$$

---

## 4. Especificación de Interfaces y Firmas Clave en Rust

El agente debe implementar estos traits y estructuras exactas para mantener desacoplados los módulos.

### 4.1. Capa de Abstracción de Sistema Operativo (`blodus-pal`)

```rust
pub trait PlatformMemory {
    /// Mapea un archivo de estado directamente a RAM (Zero-Load).
    /// Linux/macOS: mmap | Windows: CreateFileMapping + MapViewOfFile
    fn map_snapshot(path: &std::path::Path, read_only: bool) -> Result<MappedRegion, PalError>;
    fn flush_snapshot(region: &MappedRegion) -> Result<(), PalError>;
}

pub trait PlatformHotPatch {
    /// Carga un módulo compilado (.so / .dylib / .dll) respetando W^X.
    fn load_module(path: &std::path::Path) -> Result<DynamicHandle, PalError>;
    unsafe fn resolve_symbol<T>(&self, handle: &DynamicHandle, name: &str) -> Result<*const T, PalError>;
    fn unload_module(handle: DynamicHandle) -> Result<(), PalError>;
}
```

### 4.2. Grafo de Memoria Semántica (`blodus-smg`)

```rust
pub struct NodeHash([u8; 32]); // BLAKE3

pub struct ContextSlice {
    pub target_node_id: String,
    pub target_source: String,
    pub dependency_contracts: Vec<String>,
    pub estimated_tokens: usize,
}

pub trait SemanticMemoryGraph {
    fn compute_diff(&mut self, hir: &HirModule) -> Vec<NodeId>;
    fn is_verified_cached(&self, node_id: &NodeId, hash: &NodeHash) -> bool;
    fn mark_verified(&mut self, node_id: NodeId, hash: NodeHash);
    fn export_slice(&self, node_id: &NodeId) -> Result<ContextSlice, SmgError>;
}
```

### 4.3. Formato Obligatorio de Diagnósticos JSON (`blodus-ast`)

Todos los errores de compilación y contraejemplos de Z3 deben poder emitirse con `--format=json`:

```json
{
  "status": "error",
  "phase": "verifier",
  "code": "E4001",
  "node_id": "filtro_trafico::evaluar_amenaza",
  "span": { "file": "src/defensa.bld", "line": 14, "col": 9 },
  "message": "Postcondición 'ensures' no demostrada",
  "counterexample": {
    "tasa_rafaga": 10001,
    "p.entropia": 7.6,
    "result": "Accion::Permitir"
  }
}
```

---

## 5. Procedimiento de Ejecución por Fases (Protocolo para el Agente)

El agente debe ejecutar las tareas en este orden estricto, verificando `cargo test --workspace` al final de cada paso antes de avanzar:

1. **Paso 1 (Andamiaje):** Crear el Workspace de Cargo, los 10 crates vacíos y el workflow `.github/workflows/ci.yml` para Windows, Linux y macOS.
2. **Paso 2 (Frontend):** Implementar `blodus-ast`, `blodus-lexer` y `blodus-parser` siguiendo la gramática EBNF de la Sección 2. Escribir mínimo 15 pruebas unitarias de parseo válido e inválido.
3. **Paso 3 (Efectos y HIR):** Implementar `blodus-hir` y el verificador estático de `uses(...)` (una función `uses(none)` no puede llamar a una función `uses(net)`).
4. **Paso 4 (Motor Rattle):** Implementar `blodus-verifier` traduciendo expresiones aritméticas y booleanas a `z3`. Probar con 1 contrato válido (`UNSAT`) y 1 contrato roto que devuelva contraejemplo (`SAT`) en JSON.
5. **Paso 5 (SMG):** Implementar `blodus-smg` con `blake3` y almacenamiento persistente (`redb`), exponiendo `blodusc slice <node_id>`.
6. **Paso 6 (Backend MVP):** Implementar `blodus-codegen-rust` para transpilar un archivo `.bld` verificado a un binario Rust funcional.
7. **Paso 7 (Runtime Multiplataforma):** Implementar `blodus-pal` (Windows/Linux/macOS) y `blodus-runtime` (ECS SoA + Zero-Load `mmap` + Hot-Patching RCU).

---

## 6. Criterios de Aceptación (Definition of Done)

Una fase solo se considera terminada si cumple simultáneamente:

- Cero advertencias críticas de `cargo clippy --workspace`.
- 100% de pruebas pasando en Windows, Linux y macOS.
- Ningún archivo fuera de `blodus-pal` contiene bloques `#[cfg(target_os = ...)]`.
- El comando `blodusc slice` reduce en al menos un $70\%$ el tamaño de contexto frente a enviar el archivo completo en repositorios de prueba de > 10 funciones.
