# Blodus (`v0.3.0`)

**Blodus** es un lenguaje de programación de sistemas **experimental**, diseñado para flujos de trabajo con agentes de IA (verificación formal modular, memoria semántica incremental y *context slicing* para reducir el consumo de tokens).

> **Estado del proyecto:** `v0.3.0` amplía el lenguaje y el verificador con tipos algebraicos (`struct`, `enum` con payloads, `match` exhaustivo), memoria determinista por `Arena` (`uses(alloc)`), manejo de errores con `Option<T>`, `Result<T, E>` y el operador `?`, librería estándar `std/` v2 (`std/string.bld`, `std/arena.bld`), verificación formal (`rattle-wp-3`) sobre `struct`/`enum`/`match`/`Option`/`Result`/`?` y un job de CI dedicado con Z3 real (`z3-verify`). Todo el workspace se valida bajo `fmt`, `clippy -D warnings`, `cargo test` y aislamiento estricto PAL en Windows, Linux y macOS. No está listo para producción.

## Novedades clave de `v0.3.0`

- **Tipos algebraicos y *pattern matching* (`struct`, `enum`, `match`):** Estructuras mutables (`write`/`mut`), enums unitarios y con payload, `match` como expresión y sentencia con chequeo de exhaustividad (`E3005`), detección de ciclos de tipos (`E3006`) y paridad ABI de 8 bytes entre Cranelift (JIT/AOT) y Rust (`examples/structs_enums_match.bld`).
- **Memoria determinista con `Arena` y `uses(alloc)`:** Bloques `arena a { ... }` con limpieza determinista al salir de ámbito (incluso en retornos tempranos por `?`), efecto explícito `uses(alloc)` (`E3001`), análisis estático de escape (`E3008`) y retorno seguro de `str`, `[T]` y `struct` en Cranelift (`examples/arena_return_slice.bld`).
- **`Option<T>`, `Result<T, E>`, operador `?` y `std/` v2:** Constructores calificados y cortos (`Option::Some`/`Some`, `Option::None`/`None`, `Result::Ok`/`Ok`, `Result::Err`/`Err`), propagación temprana `?` con validación estricta de retorno/error (`E3009`), builtins puros de cadenas (`str_len`, `str_eq`, `str_starts_with`), sintaxis `import std/...;` y módulos `std/string.bld` y `std/arena.bld`.
- **Verificador formal extendido (`rattle-wp-3`), Z3 en CI y caso real:** Modelado formal de campos `struct`, variantes `enum`/`Option`/`Result`, ramas `match` y `?` con contraejemplos `E4001` concretos, `W4003` acotado a construcciones dinámicas (`str`, `Arena`, I/O), job `Verify with Z3` en `.github/workflows/ci.yml` y el motor de validación y liquidación `examples/verified_order_engine.bld` (6 funciones puras verificadas con 0 `W4003`).

## Primer contacto: sintaxis `v0.3.0` y compilación dual

```blodus
import std/io;
import std/string;
import std/arena;

enum OrderTier { Standard, Priority, Institutional }
enum OrderError { InvalidQty, InvalidPrice, RiskLimitExceeded, EmptyTag }

struct Order {
    id: i64,
    qty: i64,
    unit_price: i64,
    tier: OrderTier,
    bonus_bps: Option<i64>,
}

fn normalize_bonus(bonus: Option<i64>) -> Option<i64>
    uses(none)
    ensures match result {
        Some(v) => v >= 0 && v <= 10,
        None => true,
    }
{
    let raw = bonus?;
    if raw < 0 { return Some(0); }
    if raw > 10 { return Some(10); }
    return Some(raw);
}
```

Verificar contratos, compilar a ejecutable nativo (con Cranelift o Rust) y ejecutar:

```bash
cargo run --bin blodusc -- check examples/verified_order_engine.bld
cargo run --bin blodusc -- verify examples/verified_order_engine.bld --format=json
cargo run --bin blodusc -- build examples/verified_order_engine.bld --backend=cranelift -o order_engine
cargo run --bin blodusc -- run examples/verified_order_engine.bld --backend=cranelift
cargo run --bin blodusc -- run examples/verified_order_engine.bld --backend=rust
```

> Nota: `blodus-verifier` incluye un solver exacto integrado (`builtin-fm-exact`) para no depender de herramientas externas. Si `z3` está disponible en el `PATH`, el backend automático resuelve consultas vía SMT-LIB2 (`z3-smtlib2`), validado en cada push/PR por el job `Verify with Z3` en CI.

## Códigos de diagnóstico (`blodusc`)

Todos los subcomandos soportan `--format=text` (por defecto) y `--format=json` para consumo por máquinas y agentes de IA.

| Rango / Código | Fase | Significado principal |
|---|---|---|
| `E1001`–`E1004` | Lexer | Literales numéricos/cadena mal formados, caracteres inesperados o comentarios sin cerrar. |
| `E2001`–`E2005` | Parser / CLI | Errores de sintaxis, resolución/ciclos de `import`, módulos desconocidos o rutas inválidas. |
| `E3001` | HIR (efectos) | Violación de `uses(...)` (p. ej. usar `io` o `Arena`/`arena_*` sin `uses(io)` / `uses(alloc)`). |
| `E3002`–`E3004` | HIR | `node_id` duplicado (`E3002`), `clock` dentro de `system` (`E3003`), mutación de variable `for` (`E3004`). |
| `E3005` | HIR (`match`) | `match` no exhaustivo sobre `enum`, `Option<T>` o `Result<T, E>` (lista variantes faltantes). |
| `E3006` | HIR (tipos) | Ciclo recursivo de tipos por valor en `struct`/`enum` (`recursive_type_cycle`). |
| `E3007` | HIR (tipos) | Incompatibilidad de tipos, aridad de `Option`/`Result`, campos/variantes o argumentos inválidos. |
| `E3008` | HIR (escape) | Escape colgante (`dangling_escape`) de arrays en stack o valores de `Arena` local (incl. `Some`/`Ok`/`Err`/`?`). |
| `E3009` | HIR (`?`) | Uso inválido de `?` (`invalid_try_operator`): tipo no `Option`/`Result`, retorno incompatible o error `E` distinto. |
| `E4001` | Verifier | Postcondición o invariante violado con contraejemplo concreto (`counterexample`). |
| `E4002` | Verifier | El solver devolvió `Unknown` (no linealidad o presupuesto DNF excedido). |
| `E4005`–`E4008` | Verifier | Rango/refinamiento de retorno (`E4005`), `requires` de llamada (`E4006`), falta de `return` (`E4008`). |
| `W4003` / `W4004` / `W4007` | Verifier (aviso) | Construcción dinámica aún no modelada (`W4003`, p. ej. `str`/`Arena`/`io`), invariante/decreases (`W4004`) o precondición vacua (`W4007`). |
| `E5001`–`E5003` | SMG | Nodo no encontrado en `slice` (`E5001`), error de caché `redb` (`E5002`–`E5003`). |
| `E6001`–`E6103` | Codegen | Errores de transpilación `rustc` (`E60xx`) o lowering/JIT/enlazado Cranelift (`E61xx`). |

## Librería estándar (`std/` v2) y subcomandos

Módulos disponibles vía `import std::<mod>;` o `import std/<mod>;` desde cualquier directorio de trabajo:

- `std/math.bld`: `abs`, `min`, `max`, `clamp` (`uses(none)`).
- `std/array.bld`: `sum`, `find_first`, `contains` (`uses(none)`).
- `std/io.bld`: `write_int`, `write_line_int`, `write_str`, `write_line` (`uses(io)`).
- `std/string.bld`: `is_empty`, `eq`, `starts_with` (`uses(none)`), `concat_in_arena` (`uses(alloc)`).
- `std/arena.bld`: `alloc_zeroed`, `clone_str`, `join_two` (`uses(alloc)`).

Subcomandos principales:

```bash
cargo run --bin blodusc -- check examples/verified_order_engine.bld
cargo run --bin blodusc -- verify examples/verified_order_engine.bld --cache=.blodus-cache.redb
cargo run --bin blodusc -- slice examples/verified_order_engine.bld settle_order
cargo run --bin blodusc -- build examples/verified_order_engine.bld --backend=cranelift -o dist/order_engine
cargo run --bin blodusc -- run examples/verified_order_engine.bld --backend=cranelift
```

## Arquitectura del workspace

Blodus está estructurado en **11 crates Rust** dentro de un único workspace:

| Crate | Responsabilidad |
|---|---|
| `blodus-ast` | Estructuras del AST (`struct`, `enum`, `match`, `Option`/`Result`, `?`, `arena`, contratos, `Span`, diagnósticos JSON). |
| `blodus-lexer` | Tokenizador determinista del lenguaje Blodus (`while`, `for`, `..`, `?`, `import`, cuantificadores). |
| `blodus-parser` | Parser recursivo descendente + Pratt con recuperación de errores. |
| `blodus-hir` | Representación Intermedia de Alto Nivel, grafo de llamadas, tipos/exhaustividad (`E3005`–`E3009`) y efectos `uses(...)`. |
| `blodus-smg` | Grafo de Memoria Semántica: hashing incremental `BLAKE3`, persistencia en `redb` y *Context Slicing*. |
| `blodus-verifier` | Motor formal Rattle (`rattle-wp-3`): WP de `struct`/`enum`/`match`/`Option`/`Result`/`?`, bucles, arrays, Z3 SMT-LIB2 y solver exacto integrado. |
| `blodus-pal` | *Platform Abstraction Layer*: memoria mapeada (`mmap` / `CreateFileMapping`), enlazador nativo y carga dinámica en Windows, Linux y macOS. |
| `blodus-runtime` | Almacenamiento ECS SoA alineado a 64 bytes, índices generacionales, instantáneas *Zero-Load* y *Hot-Patching* RCU basado en épocas. |
| `blodus-codegen-rust` | Backend que transpila HIR verificado a Rust (0 warnings) y delega a `rustc`. |
| `blodus-codegen-cranelift` | Backend nativo directo HIR → Cranelift IR (layout uniforme de 8 bytes, JIT en memoria y AOT vía `blodus-pal`). |
| `blodus-cli` | Binario `blodusc` (`check`, `verify`, `slice`, `build`, `run`) con `std/` v2 embebido. |

### Invariante de aislamiento PAL y CI

Ningún archivo `.rs` fuera de `crates/blodus-pal` puede contener comprobaciones condicionales de sistema operativo (`target_os`). Esta regla se verifica automáticamente en `.github/workflows/ci.yml` en `windows-latest`, `ubuntu-latest` y `macos-latest`, junto con el job `z3-verify` (`Verify with Z3`) en `ubuntu-latest`.

## Benchmarks y métricas reales (`v0.3.0`)

Mediciones reales obtenidas en modo `--release` en un host Windows con `rustc 1.101.0 (4fe83d837 2026-12-22)` mediante las suites reproducibles `crates/blodus-cli/tests/examples_e2e_bench.rs` (`--test-threads=1` para evitar contención de CPU entre procesos `rustc`) y `crates/blodus-runtime/tests/runtime_bench.rs`:

| Métrica | Valor medido |
|---|---|
| Compile+Run (`hello_verified.bld`) — Cranelift JIT vs Rust `run` | `25.66 ms` vs `339.53 ms` (**13.23x** más rápido) |
| Build AOT+Exec (`hello_verified.bld`) — Cranelift AOT vs Rust `build` | Build `126.26 ms` (`exec=55.00 ms`) vs `1323.63 ms` (`exec=51.41 ms`, **10.48x** en build) |
| Compile+Run (`verified_loop_sum.bld`) — Cranelift JIT vs Rust `run` | `43.73 ms` vs `353.72 ms` (**8.09x** más rápido) |
| Build AOT+Exec (`verified_loop_sum.bld`) — Cranelift AOT vs Rust `build` | Build `161.53 ms` (`exec=48.67 ms`) vs `763.10 ms` (`exec=47.95 ms`, **4.72x** en build) |
| Compile+Run (`stdlib_showcase.bld`) — Cranelift JIT vs Rust `run` | `151.98 ms` vs `453.08 ms` (**2.98x** más rápido) |
| Build AOT+Exec (`stdlib_showcase.bld`) — Cranelift AOT vs Rust `build` | Build `258.14 ms` (`exec=48.24 ms`) vs `415.93 ms` (`exec=52.22 ms`, **1.61x** en build) |
| Compile+Run (`structs_enums_match.bld`) — Cranelift JIT vs Rust `run` | `28.74 ms` vs `337.44 ms` (**11.74x** más rápido) |
| Build AOT+Exec (`structs_enums_match.bld`) — Cranelift AOT vs Rust `build` | Build `140.68 ms` (`exec=48.43 ms`) vs `287.67 ms` (`exec=49.24 ms`, **2.04x** en build) |
| Compile+Run (`arena_return_slice.bld`) — Cranelift JIT vs Rust `run` | `43.83 ms` vs `428.76 ms` (**9.78x** más rápido) |
| Build AOT+Exec (`arena_return_slice.bld`) — Cranelift AOT vs Rust `build` | Build `148.95 ms` (`exec=50.64 ms`) vs `376.45 ms` (`exec=57.43 ms`, **2.53x** en build) |
| Compile+Run (`verified_order_engine.bld`) — Cranelift JIT vs Rust `run` | `589.52 ms` vs `962.53 ms` (**1.63x** más rápido) |
| Build AOT+Exec (`verified_order_engine.bld`) — Cranelift AOT vs Rust `build` | Build `640.90 ms` (`exec=52.06 ms`) vs `1425.89 ms` (`exec=61.44 ms`, **2.22x** en build) |
| `blodusc build` — `hello_verified.bld` (verificación + `rustc`) | `855.27 ms` |
| Verificación bucles — `verified_loop_sum.bld` (4 nodos): frío vs caché SMG (`redb`) | `67.54 ms` → `25.35 ms` (**2.66x** de aceleración) |
| Verificación cuantificadores/arrays — `verified_array_search.bld` (5 nodos): frío vs caché SMG (`redb`) | `141.81 ms` → `38.31 ms` (**3.70x** de aceleración) |
| Verificación modular — `multi_module_slice.bld` (14 nodos): frío vs caché SMG (`redb`) | `74.28 ms` → `30.37 ms` (**2.45x** de aceleración) |
| Verificación `struct`/`enum`/`match`/`?` — `verified_order_engine.bld` (6 nodos): frío vs caché SMG (`redb`) | `577.44 ms` → `41.21 ms` (**14.01x** de aceleración) |
| *Context slicing* — `multi_module_slice.bld` (`procesar_orden`) | `326` / `2187` tokens (**85.09%** de reducción) |
| *Context slicing* con `std/` — `stdlib_showcase.bld` (`compute_total`) | `233` / `1137` tokens (**79.51%** de reducción) |
| *Context slicing* con `std/` v2 — `verified_order_engine.bld` (`settle_order`) | `441` / `2133` tokens (**79.32%** de reducción) |
| ECS SoA — 100k entidades `spawn+insert` (alineado a 64 B) | `14.935 ms` (`6695726` entidades/s) |
| ECS SoA — 100k entidades `tick update` | `0.125 ms` (`799360512` entidades/s) |
| `ZeroLoadSnapshot` (100k entidades) — tamaño en disco | `1600320` bytes (`1562.81 KB` / `1.526 MB`) |
| `ZeroLoadSnapshot` (100k entidades) — escritura atómica | `13.220 ms` |
| `ZeroLoadSnapshot` (100k entidades) — apertura `mmap` | `8591.5 µs` (`8.591 ms`) |
| `ZeroLoadSnapshot` (100k entidades) — escaneo completo *zero-copy* (4 columnas) | `1084.1 µs` (`1.084 ms`, `checksum=878046096568320`) |

Reproducir en local:

```bash
cargo test --release -p blodus-cli --test examples_e2e_bench -- --nocapture --test-threads=1
cargo test --release -p blodus-runtime --test runtime_bench -- --nocapture
```

## Limitaciones conocidas (`v0.3.0`)

- El verificador WP (`rattle-wp-3`) aún emite `W4003` para construcciones con `str`, `Arena`/`arena_*` y E/S (`io`), así como para sistemas ECS (`system`, `parallel for`).
- Solo existen tipos parametrizados integrados (`Option<T>` y `Result<T, E>`); no hay genéricos definidos por el usuario ni traits.
- En el backend Rust, la función `arena::alloc_zeroed` retorna un slice inmutable (`&'a [i64]`); para mutar elementos en memoria de arena se usa `arena_alloc_array(a, count, init)`.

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
