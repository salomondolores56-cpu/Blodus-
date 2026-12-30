# Contribuir a Blodus

Gracias por tu interés en contribuir a **Blodus** (`v0.1.0`). Blodus es un lenguaje de sistemas experimental orientado a flujos de trabajo con agentes de IA, verificación formal WP/SMT y aislamiento estricto de plataforma.

## Configuración local

### Requisitos

- **Rust stable** con los componentes `clippy` y `rustfmt`:
  ```bash
  rustup toolchain install stable --component clippy,rustfmt
  ```
- **Opcional:** [Z3](https://github.com/Z3Prover/z3) en el `PATH`. Sin Z3 instalado, `blodus-verifier` utiliza automáticamente su solver exacto integrado; con Z3 disponible, puede despachar consultas SMT-LIB2 al binario externo.

### Compilar y explorar el workspace

```bash
git clone <url-del-repositorio>
cd blodus
cargo test --workspace
cargo run --bin blodusc -- --version
```

## Verificaciones obligatorias antes de abrir un PR

Todo cambio debe pasar las mismas verificaciones que ejecuta `.github/workflows/ci.yml` en `windows-latest`, `ubuntu-latest` y `macos-latest`:

1. **Formato:**
   ```bash
   cargo fmt --all -- --check
   ```
2. **Clippy sin advertencias:**
   ```bash
   cargo clippy --workspace --all-targets -- -D warnings
   ```
3. **Suite completa de pruebas:**
   ```bash
   cargo test --workspace
   ```
4. **Regla de aislamiento PAL (obligatoria):**
   Ningún archivo `.rs` fuera de `crates/blodus-pal` puede contener la cadena `target_os` (ni siquiera en comentarios o docstrings). Todo código específico de sistema operativo vive exclusivamente en `crates/blodus-pal`.
   ```bash
   # Linux / macOS / Git Bash
   find crates -path "crates/blodus-pal" -prune -o -name "*.rs" -exec grep -Hn "target_os" {} +
   ```
   ```powershell
   # Windows PowerShell 5.1
   Get-ChildItem crates -Recurse -Filter *.rs |
     Where-Object { $_.FullName -notmatch 'crates[\\/]blodus-pal[\\/]' } |
     Select-String -Pattern 'target_os'
   ```
   La salida debe ser vacía.
5. **Smoke test del CLI:**
   ```bash
   cargo run --bin blodusc -- check examples/hello_verified.bld
   cargo run --bin blodusc -- run examples/hello_verified.bld
   ```

## Términos de licencia de las contribuciones

Blodus se distribuye bajo licencia dual **MIT OR Apache-2.0** (consulta [`LICENSE`](LICENSE), [`LICENSE-MIT`](LICENSE-MIT) y [`LICENSE-APACHE`](LICENSE-APACHE)).

Salvo que indiques explícitamente lo contrario, cualquier contribución enviada intencionadamente para su inclusión en este repositorio se licenciará bajo los mismos términos duales (**MIT** o **Apache-2.0**, a elección del usuario), sin términos ni condiciones adicionales.

## Tareas recomendadas para empezar

- **Validar `blodus-pal` en Linux y macOS nativos:** Ejecutar y afinar `crates/blodus-pal/src/unix.rs` (`mmap`, `msync`, `dlopen`/`dlsym`/`dlclose` y restricciones W^X en Apple Silicon) y ampliar sus pruebas de integración multiplataforma.
- **Ampliar el motor de verificación (`crates/blodus-verifier`):**
  - Soporte para invariantes de bucle (`invariant`).
  - Demostración de terminación mediante `decreases`.
  - Cuantificadores (`forall` / `exists`) en fórmulas SMT.
- **Mejorar diagnósticos y pruebas de regresión:** Añadir casos en `crates/blodus-parser`, `crates/blodus-hir` y `crates/blodus-cli` verificando que `--format=json` devuelva diagnósticos estables y deterministas.
- **Biblioteca estándar y backend nativo:** Explorar utilidades puras en `.bld` y sentar las bases para un backend nativo directo (Cranelift o LLVM) que reemplace el transpilador MVP a Rust.
