# Blodus (`v0.2.0`)

**Blodus** es un lenguaje de programación de sistemas **experimental**, diseñado para flujos de trabajo con agentes de IA (verificación formal modular, memoria semántica incremental y *context slicing* para reducir el consumo de tokens).

> **Estado del proyecto:** `v0.2.0` amplía el prototipo experimental con un backend nativo directo en **Cranelift** (JIT y AOT), verificación formal de bucles (`invariant`, `decreases`), cuantificadores acotados (`forall` / `exists`), slices (`[T]`) con chequeo de límites (`bounds_check`), strings, E/S por pantalla y una librería estándar mínima verificada (`std/`). Todo el workspace se valida bajo `fmt`, `clippy -D warnings`, `cargo test` y aislamiento estricto PAL en Windows, Linux y macOS. No está listo para producción.

## Novedades clave de `v0.2.0`

- **Backend nativo Cranelift (`blodus-codegen-cranelift`):** Compilación directa HIR → CLIF sin pasar por `rustc`, con ejecución JIT en memoria (`blodusc run --backend=cranelift`) y emisión de objetos/binarios nativos AOT (`blodusc build --backend=cranelift`), conviviendo con `--backend=rust`.
- **Verificador formal avanzado (`blodus-verifier`):** Cálculo de Precondición Más Débil (WP) para bucles `while` y `for` (`invariant_initiation`, `invariant_preservation`, `termination_non_negative`, `termination_decrease`), cuantificadores acotados `forall` / `exists` y slices `[T]` con verificación estática de límites (`bounds_check`), invalidación incremental en `blodus-smg` (`redb`, `rattle-wp-2`) y soporte opcional de Z3 vía SMT-LIB2.
- **Lenguaje real, E/S y librería estándar (`std/`):** Soporte de bucles `while`/`for`, literales `str`, arrays/slices `[T]` (`len`, lectura/escritura), builtins de E/S (`print_int`, `println_int`, `print_str`, `println`) con efecto `uses(io)` en ambos backends, resolución recursiva de `import` (`"std/..."` y `std::...`), módulos estándar `std/math.bld`, `std/array.bld` y `std/io.bld`, y 3 nuevos ejemplos (`examples/verified_loop_sum.bld`, `examples/verified_array_search.bld`, `examples/stdlib_showcase.bld`).

## Primer contacto: de `.bld` a binario nativo

```blodus
// Programa mínimo verificado formalmente con Blodus.
// Verifica contratos en compilación y genera un binario nativo que imprime 42.

fn sumar(a: i32, b: i32) -> i32
    uses(none)
    requires a >= 0 && a <= 100 && b >= 0 && b <= 100
    ensures result == a + b
{
    return a + b;
}

fn main() -> i32
    uses(none)
    ensures result == 42
{
    return sumar(20, 22);
}
```

Verificar contratos, compilar a ejecutable nativo (con Cranelift o Rust) y ejecutar:

```bash
cargo run --bin blodusc -- check examples/hello_verified.bld
cargo run --bin blodusc -- build examples/hello_verified.bld --backend=cranelift -o hello_verified
cargo run --bin blodusc -- run examples/hello_verified.bld --backend=cranelift
cargo run --bin blodusc -- run examples/hello_verified.bld --backend=rust
# Salida en ambos backends: 42
```

> Nota: `blodus-verifier` incluye un solver exacto integrado para no depender de herramientas externas. Si `z3` está disponible en el `PATH`, el backend automático también puede resolver consultas vía SMT-LIB2.

## Inicio rápido (`blodusc`)

Todos los subcomandos soportan `--format=text` (por defecto) y `--format=json` para consumo por máquinas y agentes de IA.

### 1. `check` — Parseo, efectos (`uses`) y verificación formal

```bash
cargo run --bin blodusc -- check examples/hello_verified.bld
cargo run --bin blodusc -- check examples/stdlib_showcase.bld
cargo run --bin blodusc -- check examples/hello_verified.bld --format=json --cache=.blodus-cache.redb
```

### 2. `verify` — Verificación formal WP/SMT (contratos, bucles, arrays) y caché incremental (`redb`)

```bash
cargo run --bin blodusc -- verify examples/verified_loop_sum.bld
cargo run --bin blodusc -- verify examples/verified_array_search.bld
cargo run --bin blodusc -- verify examples/broken_contract.bld --format=json
cargo run --bin blodusc -- verify examples/multi_module_slice.bld --cache=.blodus-cache.redb
```

Cuando una obligación falla (`E4001`, `invariant_initiation`, `invariant_preservation`, `termination_non_negative`, `termination_decrease`, `bounds_check`), `blodusc` devuelve código de salida `1` y un diagnóstico JSON estructurado con contraejemplo concreto cuando aplica.

### 3. `slice` — Recorte mínimo de contexto (*Context Slicing*)

Exporta únicamente el cuerpo completo del nodo solicitado junto con las **firmas y contratos** (sin cuerpos) de sus dependencias y llamadores directos, incluyendo módulos importados desde `std/`:

```bash
cargo run --bin blodusc -- slice examples/multi_module_slice.bld procesar_orden
cargo run --bin blodusc -- slice examples/stdlib_showcase.bld compute_total
cargo run --bin blodusc -- slice examples/stdlib_showcase.bld compute_total --format=json
```

### 4. `build` — Generación de binario o librería (Cranelift AOT o Rust)

```bash
cargo run --bin blodusc -- build examples/hello_verified.bld --backend=cranelift -o dist/hello_verified
cargo run --bin blodusc -- build examples/stdlib_showcase.bld --backend=cranelift -o dist/stdlib_showcase
cargo run --bin blodusc -- build examples/hello_verified.bld --backend=rust -o dist/hello_verified_rs
cargo run --bin blodusc -- build examples/hello_verified.bld --crate-type=lib --emit-rs=dist/hello_verified.rs
```

Banderas disponibles en `build`: `-o <salida>` / `--out=<salida>`, `--crate-type=bin|lib`, `--backend=rust|cranelift`, `--emit-rs=<ruta.rs>` (solo `--backend=rust`), `--format=json|text` y `--cache=<ruta.redb>`.

### 5. `run` — Verificación y ejecución (Cranelift JIT o Rust)

```bash
cargo run --bin blodusc -- run examples/verified_loop_sum.bld --backend=cranelift
cargo run --bin blodusc -- run examples/verified_array_search.bld --backend=cranelift
cargo run --bin blodusc -- run examples/stdlib_showcase.bld --backend=cranelift
cargo run --bin blodusc -- run examples/stdlib_showcase.bld --backend=rust --format=json
```

## Arquitectura del workspace

Blodus está estructurado en **11 crates Rust** dentro de un único workspace:

| Crate | Responsabilidad |
|---|---|
| `blodus-ast` | Estructuras del AST (contratos, bucles, cuantificadores, slices, imports), `Span` y diagnósticos JSON. |
| `blodus-lexer` | Tokenizador determinista del lenguaje Blodus (`while`, `for`, `..`, `import`, cuantificadores). |
| `blodus-parser` | Parser recursivo descendente + Pratt con recuperación de errores. |
| `blodus-hir` | Representación Intermedia de Alto Nivel (desugared), grafo de llamadas y verificador estático de efectos `uses(...)`. |
| `blodus-smg` | Grafo de Memoria Semántica: hashing incremental `BLAKE3`, persistencia en `redb` y *Context Slicing*. |
| `blodus-verifier` | Motor formal Rattle (`rattle-wp-2`): WP de bucles/terminación/límites, cuantificadores acotados, driver SMT-LIB2 para Z3 y solver exacto integrado. |
| `blodus-pal` | *Platform Abstraction Layer*: memoria mapeada (`mmap` / `CreateFileMapping`), enlazador nativo y carga dinámica de módulos en Windows, Linux y macOS. |
| `blodus-runtime` | Almacenamiento ECS SoA alineado a 64 bytes, índices generacionales, instantáneas *Zero-Load* y *Hot-Patching* RCU basado en épocas. |
| `blodus-codegen-rust` | Backend que transpila HIR verificado (bucles, slices, strings, E/S y *proof erasure*) a Rust y delega a `rustc`. |
| `blodus-codegen-cranelift` | Backend nativo directo HIR → Cranelift IR con ejecución JIT en memoria y emisión AOT de objetos/ejecutables vía `blodus-pal`. |
| `blodus-cli` | Binario `blodusc` (`check`, `verify`, `slice`, `build`, `run`) con resolución recursiva de `std/`. |

### Invariante de aislamiento PAL

Ningún archivo `.rs` fuera de `crates/blodus-pal` puede contener comprobaciones condicionales de sistema operativo (`target_os`). Esta regla se verifica automáticamente en CI (`.github/workflows/ci.yml`) en las tres plataformas (`windows-latest`, `ubuntu-latest`, `macos-latest`).

## Benchmarks y métricas reales (`v0.2.0`)

Mediciones reales obtenidas en modo `--release` en un host Windows con `rustc 1.101.0 (4fe83d837 2026-12-22)` mediante las suites reproducibles `crates/blodus-cli/tests/examples_e2e_bench.rs` (`--test-threads=1` para evitar contención de CPU entre procesos `rustc`) y `crates/blodus-runtime/tests/runtime_bench.rs`:

| Métrica | Valor medido |
|---|---|
| Compile+Run (`hello_verified.bld`) — Cranelift JIT vs Rust `run` | `28.01 ms` vs `333.91 ms` (**11.92x** más rápido) |
| Build AOT+Exec (`hello_verified.bld`) — Cranelift AOT vs Rust `build` | Build `440.14 ms` (`exec=81.84 ms`) vs `743.21 ms` (`exec=50.81 ms`, **1.69x** en build) |
| Compile+Run (`verified_loop_sum.bld`) — Cranelift JIT vs Rust `run` | `50.78 ms` vs `413.72 ms` (**8.15x** más rápido) |
| Build AOT+Exec (`verified_loop_sum.bld`) — Cranelift AOT vs Rust `build` | Build `168.13 ms` (`exec=55.44 ms`) vs `778.36 ms` (`exec=56.03 ms`, **4.63x** en build) |
| Compile+Run (`stdlib_showcase.bld`) — Cranelift JIT vs Rust `run` | `169.83 ms` vs `455.73 ms` (**2.68x** más rápido) |
| Build AOT+Exec (`stdlib_showcase.bld`) — Cranelift AOT vs Rust `build` | Build `282.53 ms` (`exec=52.10 ms`) vs `441.82 ms` (`exec=50.18 ms`, **1.56x** en build) |
| `blodusc build` — `hello_verified.bld` (verificación + `rustc`) | `725.73 ms` |
| Verificación bucles — `verified_loop_sum.bld` (4 nodos): frío vs caché SMG (`redb`) | `67.84 ms` → `24.59 ms` (**2.76x** de aceleración) |
| Verificación cuantificadores/arrays — `verified_array_search.bld` (5 nodos): frío vs caché SMG (`redb`) | `162.22 ms` → `37.18 ms` (**4.36x** de aceleración) |
| Verificación modular — `multi_module_slice.bld` (14 nodos): frío vs caché SMG (`redb`) | `92.05 ms` → `43.31 ms` (**2.13x** de aceleración) |
| *Context slicing* — `multi_module_slice.bld` (`procesar_orden`) | `326` / `2187` tokens (**85.09%** de reducción) |
| *Context slicing* con `std/` — `stdlib_showcase.bld` (`compute_total`) | `233` / `1137` tokens (**79.51%** de reducción) |
| ECS SoA — 100k entidades `spawn+insert` (alineado a 64 B) | `11.028 ms` (`9067992` entidades/s) |
| ECS SoA — 100k entidades `tick update` | `0.087 ms` (`1146788991` entidades/s) |
| `ZeroLoadSnapshot` (100k entidades) — tamaño en disco | `1600320` bytes (`1562.81 KB` / `1.526 MB`) |
| `ZeroLoadSnapshot` (100k entidades) — escritura atómica | `14.139 ms` |
| `ZeroLoadSnapshot` (100k entidades) — apertura `mmap` | `8099.7 µs` (`8.100 ms`) |
| `ZeroLoadSnapshot` (100k entidades) — escaneo completo *zero-copy* (4 columnas) | `853.5 µs` (`0.854 ms`, `checksum=878046096568320`) |

Reproducir en local:

```bash
cargo test --release -p blodus-cli --test examples_e2e_bench -- --nocapture --test-threads=1
cargo test --release -p blodus-runtime --test runtime_bench -- --nocapture
```

## Estado de la hoja de ruta y próximos pasos

Completado en `v0.2.0`:
- Backend nativo Cranelift (JIT + AOT), optimización PAL en `unix.rs` y soporte de bucles, strings, arrays/slices y E/S en ambos backends.
- Verificador formal Rattle `v2` con `invariant`, `decreases`, cuantificadores acotados `forall`/`exists`, `bounds_check` y caché incremental `redb`.
- Librería estándar mínima verificada (`std/math.bld`, `std/array.bld`, `std/io.bld`) con resolución recursiva de módulos.

Próximos pasos (`v0.3.0` / contribución comunitaria):
1. **Validación nativa en Linux y macOS:** Pruebas exhaustivas en hardware real (incluyendo Apple Silicon W^X y enlazado AOT en múltiples distribuciones).
2. **Structs, flotantes y sistemas ECS en Cranelift:** Bajar `type ... = struct`, aritmética `f32`/`f64` y `system`/`parallel for` al backend nativo Cranelift.
3. **Expansión de `std/` y verificador:** Cadenas dinámicas, colecciones con propiedad/capacidad y verificación de sistemas ECS paralelos.

## Documentación técnica

- [Historial de cambios (`CHANGELOG.md`)](CHANGELOG.md)
- [Especificación de arquitectura (RFC-0001)](docs/blodus_architecture_spec.md)
- [Blueprint de implementación y ecuaciones](docs/blodus_implementation_blueprint.md)
- [Guía de contribución](CONTRIBUTING.md)

## Licencia

Blodus se distribuye bajo licencia dual, a tu elección:

- **MIT License** ([`LICENSE-MIT`](LICENSE-MIT))
- **Apache License, Version 2.0** ([`LICENSE-APACHE`](LICENSE-APACHE))

Consulta [`LICENSE`](LICENSE) para más detalles.
