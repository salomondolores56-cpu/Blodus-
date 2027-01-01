use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use blodus_codegen_rust::{compile_rust_source, generate_rust, CrateType};
use blodus_hir::{lower_and_check, HirModule};
use blodus_parser::parse;

use crate::{
    emit_object, run_main_jit, CompileMode, CraneliftError, JitProgram, JitValue, ObjectKind,
    CRATE_NAME,
};

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempArtifact(PathBuf);

impl TempArtifact {
    fn new(label: &str, ext: &str) -> Self {
        let seq = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "blodus_cl_test_{}_{seq}_{label}{ext}",
            std::process::id()
        ));
        Self(path)
    }

    fn path(&self) -> &std::path::Path {
        &self.0
    }
}

impl Drop for TempArtifact {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

fn build_hir(file: &str, src: &str) -> HirModule {
    let parsed = parse(file, src);
    assert!(
        parsed.is_ok(),
        "errores de parseo: {:?}",
        parsed.diagnostics
    );
    let checked = lower_and_check(&parsed.program);
    assert!(
        checked.is_ok(),
        "errores de HIR/efectos: {:?}",
        checked.diagnostics
    );
    checked.module
}

fn run_with_rust_backend(hir: &HirModule, label: &str) -> String {
    let generated = generate_rust(hir).expect("generate_rust");
    let wrapped = format!(
        "#[allow(dead_code)]\nmod __blodus_program {{\n{generated}\n}}\n\nfn main() {{\n    println!(\"{{:?}}\", __blodus_program::main());\n}}\n"
    );
    let bin = TempArtifact::new(label, std::env::consts::EXE_SUFFIX);
    compile_rust_source(&wrapped, bin.path(), CrateType::Bin)
        .unwrap_or_else(|e| panic!("falló rustc para {label}:\n{e}\n--- fuente ---\n{wrapped}"));
    let output = Command::new(bin.path())
        .output()
        .unwrap_or_else(|e| panic!("no se pudo ejecutar '{}': {e}", bin.path().display()));
    assert!(
        output.status.success(),
        "binario rust {label} falló: stderr={}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8_lossy(&output.stdout).trim().to_string()
}

#[test]
fn identifies_crate() {
    assert_eq!(CRATE_NAME, "blodus-codegen-cranelift");
}

#[test]
fn arithmetic_i32_and_i64_with_negation() {
    let hir = build_hir(
        "arith.bld",
        r#"
fn calc_i32(a: i32, b: i32) -> i32 uses(none) {
    let s = a + b;
    let d = a - b;
    let p = s * d;
    let q = p / 3;
    let r = q % 7;
    return -r + (-5);
}

fn calc_i64(a: i64, b: i64) -> i64 uses(none) {
    let c: i64 = 1000000000000;
    return (a * b + c) - (-42);
}
"#,
    );

    let jit = JitProgram::compile(&hir, CompileMode::Library).expect("compile jit");
    assert_eq!(
        jit.call("calc_i32", &[10, 4]).expect("call calc_i32"),
        Some(JitValue::Int(-5))
    );
    assert_eq!(
        jit.call("calc_i32", &[11, 2]).expect("call calc_i32"),
        Some(JitValue::Int(-9))
    );
    assert_eq!(
        jit.call("calc_i64", &[1000, 2000]).expect("call calc_i64"),
        Some(JitValue::Int(1_000_002_000_042))
    );
}

#[test]
fn conditionals_if_else_chain_nested_and_bool() {
    let hir = build_hir(
        "cond.bld",
        r#"
fn clasificar(x: i32) -> i32 uses(none) {
    if x < 0 {
        return -1;
    } else if x == 0 {
        return 0;
    } else {
        if x > 10 {
            return 2;
        }
        return 1;
    }
}

fn es_par(x: i32) -> bool uses(none) {
    if x % 2 == 0 {
        return true;
    } else {
        return false;
    }
}
"#,
    );

    let jit = JitProgram::compile(&hir, CompileMode::Library).expect("compile jit");
    assert_eq!(
        jit.call("clasificar", &[-5]).unwrap(),
        Some(JitValue::Int(-1))
    );
    assert_eq!(
        jit.call("clasificar", &[0]).unwrap(),
        Some(JitValue::Int(0))
    );
    assert_eq!(
        jit.call("clasificar", &[3]).unwrap(),
        Some(JitValue::Int(1))
    );
    assert_eq!(
        jit.call("clasificar", &[99]).unwrap(),
        Some(JitValue::Int(2))
    );

    assert_eq!(
        jit.call("es_par", &[4]).unwrap(),
        Some(JitValue::Bool(true))
    );
    assert_eq!(
        jit.call("es_par", &[7]).unwrap(),
        Some(JitValue::Bool(false))
    );
}

#[test]
fn short_circuit_logical_operators_prevent_div_by_zero() {
    let hir = build_hir(
        "short_circuit.bld",
        r#"
fn safe_div_gt_one(a: i32, b: i32) -> bool uses(none) {
    if b != 0 && a / b > 1 {
        return true;
    }
    return false;
}

fn safe_or(a: i32, b: i32) -> bool uses(none) {
    return b == 0 || a / b > 1;
}

fn safe_implies(a: i32, b: i32) -> bool uses(none) {
    return (b != 0) ==> (a / b >= 2);
}
"#,
    );

    let jit = JitProgram::compile(&hir, CompileMode::Library).expect("compile jit");
    assert_eq!(
        jit.call("safe_div_gt_one", &[10, 0]).unwrap(),
        Some(JitValue::Bool(false))
    );
    assert_eq!(
        jit.call("safe_div_gt_one", &[10, 2]).unwrap(),
        Some(JitValue::Bool(true))
    );
    assert_eq!(
        jit.call("safe_or", &[10, 0]).unwrap(),
        Some(JitValue::Bool(true))
    );
    assert_eq!(
        jit.call("safe_implies", &[10, 0]).unwrap(),
        Some(JitValue::Bool(true))
    );
    assert_eq!(
        jit.call("safe_implies", &[10, 5]).unwrap(),
        Some(JitValue::Bool(true))
    );
    assert_eq!(
        jit.call("safe_implies", &[9, 5]).unwrap(),
        Some(JitValue::Bool(false))
    );
}

#[test]
fn function_calls_recursion_and_hot_module_calls() {
    let hir = build_hir(
        "calls.bld",
        r#"
fn paso1(x: i32) -> i32 uses(none) { return x + 3; }
fn paso2(x: i32) -> i32 uses(none) { return paso1(x) * 2; }
fn paso3(x: i32) -> i32 uses(none) { return paso2(x) - 1; }

fn fact(n: i32) -> i32 uses(none) {
    if n <= 1 {
        return 1;
    }
    return n * fact(n - 1);
}

hot_module m {
    fn a(x: i32) -> i32 uses(none) {
        return x * 10;
    }
    fn b(x: i32) -> i32 uses(none) {
        return a(x) + 7;
    }
}
"#,
    );

    let jit = JitProgram::compile(&hir, CompileMode::Library).expect("compile jit");
    assert_eq!(jit.call("paso3", &[4]).unwrap(), Some(JitValue::Int(13)));
    assert_eq!(jit.call("fact", &[6]).unwrap(), Some(JitValue::Int(720)));
    assert_eq!(jit.call("m::b", &[3]).unwrap(), Some(JitValue::Int(37)));
}

#[test]
fn locals_mut_compound_assign_and_shadowing() {
    let hir = build_hir(
        "locals.bld",
        r#"
fn locals_demo(n: i32) -> i32 uses(none) {
    let mut acc: i32 = n;
    acc += 5;
    acc *= 2;
    let acc: i32 = acc - 3;
    return acc;
}
"#,
    );

    let jit = JitProgram::compile(&hir, CompileMode::Library).expect("compile jit");
    assert_eq!(
        jit.call("locals_demo", &[10]).unwrap(),
        Some(JitValue::Int(27))
    );
}

#[test]
fn unsigned_ops_and_math_builtins() {
    let hir = build_hir(
        "unsigned_builtins.bld",
        r#"
fn udiv_mod(a: u32, b: u32) -> u32 uses(none) {
    return a / b + a % b;
}

fn ucmp(a: u32, b: u32) -> bool uses(none) {
    return a > b;
}

fn builtins_i32(a: i32, b: i32) -> i32 uses(none) {
    let hi = max(a, b);
    let lo = min(a, b);
    return abs(lo) + hi;
}
"#,
    );

    let jit = JitProgram::compile(&hir, CompileMode::Library).expect("compile jit");
    let big = 0xFFFF_FFF3u32 as i64;
    assert_eq!(
        jit.call("udiv_mod", &[big, 16]).unwrap(),
        Some(JitValue::UInt(
            (0xFFFF_FFF3u32 / 16 + 0xFFFF_FFF3u32 % 16) as u64
        ))
    );
    assert_eq!(
        jit.call("ucmp", &[big, 1]).unwrap(),
        Some(JitValue::Bool(true))
    );
    assert_eq!(
        jit.call("builtins_i32", &[-9, 4]).unwrap(),
        Some(JitValue::Int(13))
    );
}

#[test]
fn reports_expected_unsupported_and_type_errors() {
    let struct_hir = build_hir(
        "struct_err.bld",
        r#"
type P = struct { x: i32 };
fn f(p: P) -> i32 uses(none) { return 0; }
"#,
    );
    assert!(matches!(
        JitProgram::compile(&struct_hir, CompileMode::Library),
        Err(CraneliftError::Unsupported(_))
    ));

    let float_hir = build_hir(
        "float_err.bld",
        r#"
fn f() -> i32 uses(none) {
    let x = 1.5;
    return 0;
}
"#,
    );
    assert!(matches!(
        JitProgram::compile(&float_hir, CompileMode::Library),
        Err(CraneliftError::Unsupported(_))
    ));

    let mut_hir = build_hir(
        "immut_err.bld",
        r#"
fn f() -> i32 uses(none) {
    let x: i32 = 1;
    x = 2;
    return x;
}
"#,
    );
    assert!(matches!(
        JitProgram::compile(&mut_hir, CompileMode::Library),
        Err(CraneliftError::Type(_))
    ));

    let no_main_hir = build_hir(
        "no_main.bld",
        r#"
fn helper(x: i32) -> i32 uses(none) { return x + 1; }
"#,
    );
    assert!(matches!(
        run_main_jit(&no_main_hir),
        Err(CraneliftError::Unsupported(_))
    ));
}

#[test]
fn equivalence_with_rust_backend_across_multiple_programs() {
    let cases = [
        (
            "eq_arith",
            r#"
fn sumar(a: i32, b: i32) -> i32 uses(none) { return a + b; }
fn main() -> i32 uses(none) { return sumar(20, 22); }
"#,
        ),
        (
            "eq_branch",
            r#"
fn abs_val(x: i32) -> i32 uses(none) {
    if x < 0 { return -x; }
    return x;
}
fn main() -> i32 uses(none) {
    let mut s: i32 = abs_val(-17);
    s += abs_val(25);
    return s;
}
"#,
        ),
        (
            "eq_i64",
            r#"
fn mul_big(a: i64, b: i64) -> i64 uses(none) {
    return a * b - 7;
}
fn main() -> i64 uses(none) {
    return mul_big(1000000, -3000);
}
"#,
        ),
        (
            "eq_bool",
            r#"
fn check(x: i32, y: i32) -> bool uses(none) {
    return x < y && y != 0;
}
fn main() -> bool uses(none) {
    return check(5, 10) && !check(10, 5);
}
"#,
        ),
    ];

    for (label, src) in cases {
        let hir = build_hir(&format!("{label}.bld"), src);
        let jit_val = run_main_jit(&hir)
            .unwrap_or_else(|e| panic!("jit failed for {label}: {e}"))
            .unwrap_or_else(|| panic!("expected return value for {label}"));
        let rust_out = run_with_rust_backend(&hir, label);
        assert_eq!(
            jit_val.to_string(),
            rust_out,
            "mismatch between Cranelift and Rust backend for {label}"
        );
    }
}

#[test]
fn emit_object_library_produces_non_empty_bytes() {
    let hir = build_hir(
        "obj_lib.bld",
        r#"
fn add(a: i32, b: i32) -> i32 uses(none) {
    return a + b;
}
"#,
    );
    let bytes = emit_object(&hir, ObjectKind::Library).expect("emit_object");
    assert!(!bytes.is_empty(), "expected non-empty native object bytes");
}
