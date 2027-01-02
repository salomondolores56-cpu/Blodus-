# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.3.0] - 2027-01-02

### Added
- **Algebraic data types & pattern matching (Hito A):**
  - `struct` declarations, struct literals, and field mutations (`write` / `mut`).
  - `enum` declarations with unit and tuple payloads, plus expression and statement `match` with static exhaustiveness checking (`E3005`) and recursive type cycle detection (`E3006`).
  - Uniform 8-byte `TypeLayout` & `sret` ABI in `blodus-codegen-cranelift` (JIT + AOT) and zero-warning Rust emission in `blodus-codegen-rust` (`examples/structs_enums_match.bld`).
- **Deterministic `Arena` memory & `uses(alloc)` (Hito B):**
  - Scoped `arena a { ... }` bump allocator blocks with static `uses(alloc)` effect enforcement (`E3001`), `arena_alloc_array`, `arena_clone_str`, and `arena_concat_str`.
  - Static escape analysis (`E3008`) rejecting dangling stack slices and local-arena values while enabling safe `str`, `[T]`, and `struct` returns in Cranelift (`examples/arena_return_slice.bld`).
- **`Option<T>`, `Result<T, E>`, `?` operator & `std/` v2 (Hito C):**
  - Built-in parameterized `Option<T>` (`Some`/`None`, `Option::Some`/`Option::None`) and `Result<T, E>` (`Ok`/`Err`, `Result::Ok`/`Result::Err`) with `match` exhaustiveness (`E3005`), SMG `BLAKE3` signature tracking, 8-byte Cranelift ABI, and zero-warning Rust codegen.
  - Early-propagation `?` operator with type/error compatibility checking (`E3009`), payload escape analysis (`E3008`), and deterministic local `Arena` cleanup on early `?` return in Cranelift.
  - Pure string builtins (`str_len`, `str_eq`, `str_starts_with`), unquoted slash imports (`import std/string;`, `import std/arena;`), and `std/` v2 modules (`std/string.bld`, `std/arena.bld`) embedded in `blodusc`.
- **Extended formal verifier, Z3 CI & real-world example (Hito D):**
  - Formal verifier (`blodus-verifier`, `rattle-wp-3`) extended to `struct` fields/literals/mutations, `enum` payloads, `Option<T>`, `Result<T, E>`, `match`, `?` early returns, and composite callee arguments/returns with concrete `E4001` counterexamples.
  - Dedicated `z3-verify` (`Verify with Z3`) job in `.github/workflows/ci.yml` validating SMT-LIB2 export and Z3 verification (`"backend":"z3-smtlib2"`).
  - End-to-end example `examples/verified_order_engine.bld` combining `struct`, `enum`, `match`, `Option<T>`, `Result<T, E>`, `?`, `Arena`, `std/io`, `std/string`, `std/arena`, and 6 formally verified pure functions (0 `W4003` warnings).
  - Expanded `--release` benchmarks in `crates/blodus-cli/tests/examples_e2e_bench.rs` covering `structs_enums_match.bld`, `arena_return_slice.bld`, and `verified_order_engine.bld` (compile+run, cold vs `redb` cache verify, and `blodusc slice`).

### Changed
- Bumped `[workspace.package] version` from `0.2.0` to `0.3.0` (`blodusc --version` reports `blodusc 0.3.0`).
- Updated `.github/workflows/ci.yml` CLI smoke tests (both `check`/`verify`/`run` and `build` AOT parity) to include `examples/structs_enums_match.bld`, `examples/arena_return_slice.bld`, and `examples/verified_order_engine.bld`.

### Fixed
- Synchronized reader startup deterministically in `blodus-runtime` RCU epoch tests.

## [0.2.0] - 2027-01-01

### Added
- **Native Cranelift backend (`blodus-codegen-cranelift`):**
  - Direct HIR-to-CLIF lowering supporting in-memory JIT execution (`blodusc run --backend=cranelift`) and native AOT object/executable generation (`blodusc build --backend=cranelift`) via `blodus-pal`.
  - ABI-safe JIT trampolines and stdout capture (`JitProgram::run_main_with_stdout`, `run_main_jit_with_stdout`).
  - Non-variadic libc `putchar`-based AOT runtime helpers for `print_int`, `println_int`, `print_str`, and `println`.
  - `while`/`for` control-flow lowering, static UTF-8 `str` data lowering, stack-allocated `[T]` array literals with runtime bounds traps, and `len(arr)`.
- **Advanced formal verifier (`blodus-verifier`, `rattle-wp-2`):**
  - Loop verification obligations (`invariant_initiation`, `invariant_preservation`, `termination_non_negative`, `termination_decrease`) for `while` and `for` loops with early-return soundness.
  - Bounded `forall`/`exists` quantifiers in contracts and invariants, plus array/slice `[T]` encoding with path-sensitive `bounds_check` obligations.
  - Inductive step preservation, read-over-write axioms, concrete array model evaluation, and valid SMT-LIB2 emission for optional Z3 cross-checking.
  - Structural hashing updates in `blodus-smg` so changes to `invariant`, `decreases`, or quantifiers invalidate `redb` cache entries.
- **Language, standard library, and CLI (`std/`, `blodus-cli`):**
  - `import "std/..."` and `import std::...` syntax, recursive import resolution from any working directory (including `BLODUS_STD_DIR` and embedded `std/` fallback), diamond deduplication, and cycle diagnostics (`E2002`).
  - Verified minimal standard library: `std/math.bld` (`abs`, `min`, `max`, `clamp`), `std/array.bld` (`sum`, `find_first`, `contains`), and `std/io.bld` (`write_int`, `write_line_int`, `write_str`, `write_line` with `uses(io)`).
  - Three verified end-to-end examples: `examples/verified_loop_sum.bld`, `examples/verified_array_search.bld`, and `examples/stdlib_showcase.bld`.
  - Expanded `--release` benchmarks in `crates/blodus-cli/tests/examples_e2e_bench.rs` comparing Cranelift JIT/AOT vs Rust, loop/quantifier `redb` cache speedups, and `std/` context slicing token reduction.

### Changed
- Optimized `crates/blodus-pal/src/unix.rs` (`mmap`/`msync`/linker handling) and expanded cross-platform linking in `blodus-pal`.
- Updated `blodus-codegen-rust` to emit `while`, `for`, `str`, `[T]` slices, `len()`, and `print_int`/`println_int`/`print_str`/`println` builtins with proof erasure comments.
- Updated `.github/workflows/ci.yml` CLI smoke test to run `check`, `verify`, and `run` across `examples/hello_verified.bld` and v0.2.0 examples on both `--backend=cranelift` and `--backend=rust`.
- Bumped workspace and all 11 internal crates from `0.1.0` to `0.2.0`.

### Fixed
- Fixed YAML indentation and added `-Force` to `Compress-Archive` in `.github/workflows/release.yml` and verified `.github/dependabot.yml`.
- Accounted for all imported module sources in `blodusc slice` token-reduction reporting.

## [0.1.0] - 2026-12-31

### Added
- Initial experimental Blodus MVP workspace (`blodus-ast`, `blodus-lexer`, `blodus-parser`, `blodus-hir`, `blodus-smg`, `blodus-verifier`, `blodus-pal`, `blodus-runtime`, `blodus-codegen-rust`, `blodus-cli`).
- Weakest-Precondition (`rattle-wp-1`) verification for straight-line functions, conditionals, refinements, and modular calls with concrete counterexamples (`E4001`, `E4005`, `E4006`, `E4008`).
- `BLAKE3` + `redb` incremental Semantic Memory Graph and `blodusc slice` context slicing.
- 64-byte-aligned SoA ECS storage, epoch-based RCU hot-patching, and `ZeroLoadSnapshot` mmap runtime.
- Deterministic Rust transpiler backend (`blodus-codegen-rust`) and strict PAL isolation enforced in CI.
