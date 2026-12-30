# Blodus (`v0.1.0`)

**Blodus** es un lenguaje de programación de sistemas **experimental**, diseñado para flujos de trabajo con agentes de IA (verificación formal modular, memoria semántica incremental y *context slicing* para reducir el consumo de tokens).

> **Estado del proyecto:** `v0.1.0` es un prototipo temprano desarrollado con asistencia de IA bajo verificación formal por Precondición Más Débil (WP) / SMT y una batería estricta de pruebas automatizadas (`fmt`, `clippy -D warnings`, `cargo test` y aislamiento PAL en Windows, Linux y macOS). No está listo para producción.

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

Verificar contratos, compilar a ejecutable nativo (transpilando a Rust en el MVP) y ejecutar:

```bash
cargo run --bin blodusc -- check examples/hello_verified.bld
cargo run --bin blodusc -- build examples/hello_verified.bld -o hello_verified
cargo run --bin blodusc -- run examples/hello_verified.bld
# Salida: 42
```

> Nota: `blodus-verifier` incluye un solver exacto integrado para no depender de herramientas externas. Si `z3` está disponible en el `PATH`, el backend automático también puede resolver consultas vía SMT-LIB2.

## Inicio rápido (`blodusc`)

Todos los subcomandos soportan `--format=text` (por defecto) y `--format=json` para consumo por máquinas y agentes de IA.

### 1. `check` — Parseo, efectos (`uses`) y verificación formal

```bash
cargo run --bin blodusc -- check examples/hello_verified.bld
cargo run --bin blodusc -- check examples/hello_verified.bld --format=json --cache=.blodus-cache.redb
```

### 2. `verify` — Verificación formal WP/SMT y caché incremental (`redb`)

```bash
cargo run --bin blodusc -- verify examples/broken_contract.bld --format=json
cargo run --bin blodusc -- verify examples/multi_module_slice.bld --cache=.blodus-cache.redb
```

Cuando un contrato `ensures` falla, `blodusc` devuelve código de salida `1` y un diagnóstico JSON estructurado (`E4001`) con un contraejemplo concreto listo para parchear la función.

### 3. `slice` — Recorte mínimo de contexto (*Context Slicing*)

Exporta únicamente el cuerpo completo del nodo solicitado junto con las **firmas y contratos** (sin cuerpos) de sus dependencias y llamadores directos:

```bash
cargo run --bin blodusc -- slice examples/multi_module_slice.bld procesar_orden
cargo run --bin blodusc -- slice examples/multi_module_slice.bld procesar_orden --format=json
```

### 4. `build` — Generación de binario o librería

```bash
cargo run --bin blodusc -- build examples/hello_verified.bld -o dist/hello_verified
cargo run --bin blodusc -- build examples/hello_verified.bld --crate-type=lib --emit-rs=dist/hello_verified.rs
```

Banderas disponibles en `build`: `-o <salida>` / `--out=<salida>`, `--crate-type=bin|lib`, `--emit-rs=<ruta.rs>`, `--format=json|text` y `--cache=<ruta.redb>`.

### 5. `run` — Verificación, compilación temporal y ejecución

```bash
cargo run --bin blodusc -- run examples/hello_verified.bld
cargo run --bin blodusc -- run examples/hello_verified.bld --format=json
```

## Arquitectura del workspace

Blodus está estructurado en 10 crates Rust dentro de un único workspace:

| Crate | Responsabilidad |
|---|---|
| `blodus-ast` | Estructuras del AST, `Span` y diagnósticos estructurados en JSON. |
| `blodus-lexer` | Tokenizador determinista del núcleo mínimo de Blodus. |
| `blodus-parser` | Parser recursivo descendente con recuperación de errores. |
| `blodus-hir` | Representación Intermedia de Alto Nivel (desugared) y verificador estático de efectos `uses(...)`. |
| `blodus-smg` | Grafo de Memoria Semántica: hashing incremental `BLAKE3`, persistencia en `redb` y *Context Slicing*. |
| `blodus-verifier` | Motor formal Rattle: cálculo de Precondición Más Débil (WP), driver SMT-LIB2 para Z3 y solver exacto integrado. |
| `blodus-pal` | *Platform Abstraction Layer*: memoria mapeada (`mmap` / `CreateFileMapping`) y carga dinámica de módulos en Windows, Linux y macOS. |
| `blodus-runtime` | Almacenamiento ECS SoA alineado a 64 bytes, índices generacionales, instantáneas *Zero-Load* y *Hot-Patching* RCU basado en épocas. |
| `blodus-codegen-rust` | Backend MVP que transpila HIR verificado a código Rust y delega la compilación final a `rustc`. |
| `blodus-cli` | Binario `blodusc` (`check`, `verify`, `slice`, `build`, `run`). |

### Invariante de aislamiento PAL

Ningún archivo `.rs` fuera de `crates/blodus-pal` puede contener comprobaciones condicionales de sistema operativo (`target_os`). Esta regla se verifica automáticamente en CI (`.github/workflows/ci.yml`) en las tres plataformas (`windows-latest`, `ubuntu-latest`, `macos-latest`).

## Benchmarks y métricas reales

Mediciones obtenidas en modo `--release` en un host Windows con `rustc 1.101.0 (4fe83d837 2026-12-22)` mediante las suites reproducibles `crates/blodus-cli/tests/examples_e2e_bench.rs` y `crates/blodus-runtime/tests/runtime_bench.rs`:

| Métrica | Valor medido |
|---|---|
| *Context slicing* — `multi_module_slice.bld` (`procesar_orden`) | `321` / `2111` tokens (**84.79%** de reducción) |
| Verificación fría — `multi_module_slice.bld` (14 nodos) | `92.97 ms` |
| Verificación con caché SMG (`redb`) — `multi_module_slice.bld` (14 nodos) | `25.10 ms` (**3.70x** de aceleración) |
| `blodusc build` — `hello_verified.bld` (verificación + `rustc`) | `892.41 ms` |
| ECS SoA — 100k entidades `spawn+insert` (alineado a 64 B) | `11.108 ms` (`9002521` entidades/s) |
| ECS SoA — 100k entidades `tick update` | `0.127 ms` (`786782061` entidades/s) |
| `ZeroLoadSnapshot` (100k entidades) — tamaño en disco | `1600320` bytes (`1562.81 KB` / `1.526 MB`) |
| `ZeroLoadSnapshot` (100k entidades) — escritura atómica | `13.009 ms` |
| `ZeroLoadSnapshot` (100k entidades) — apertura `mmap` | `6644.8 µs` (`6.645 ms`) |
| `ZeroLoadSnapshot` (100k entidades) — escaneo completo *zero-copy* (4 columnas) | `819.7 µs` (`0.820 ms`, `checksum=878046096568320`) |

Reproducir en local:

```bash
cargo test --release -p blodus-cli --test examples_e2e_bench -- --nocapture
cargo test --release -p blodus-runtime --test runtime_bench -- --nocapture
```

## Hoja de ruta de contribución comunitaria

1. **Validar y optimizar `crates/blodus-pal/src/unix.rs` en Linux y macOS nativos:** Verificar rendimiento y semántica de `mmap`/`msync`, carga dinámica (`dlopen`/`dlsym`/`dlclose`) y cumplimiento estricto de políticas W^X en Apple Silicon.
2. **Extender `blodus-verifier`:** Añadir soporte completo para invariantes de bucle (`invariant`), métricas de terminación (`decreases`) y cuantificadores (`forall` / `exists`).
3. **Biblioteca estándar y backend nativo:** Construir utilidades puras en `.bld` y avanzar desde el transpilador MVP (`blodus-codegen-rust`) hacia generación nativa directa con Cranelift o LLVM.

## Documentación técnica

- [Especificación de arquitectura (RFC-0001)](docs/blodus_architecture_spec.md)
- [Blueprint de implementación y ecuaciones](docs/blodus_implementation_blueprint.md)
- [Guía de contribución](CONTRIBUTING.md)

## Licencia

Blodus se distribuye bajo licencia dual, a tu elección:

- **MIT License** ([`LICENSE-MIT`](LICENSE-MIT))
- **Apache License, Version 2.0** ([`LICENSE-APACHE`](LICENSE-APACHE))

Consulta [`LICENSE`](LICENSE) para más detalles.
