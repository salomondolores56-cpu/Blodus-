use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use blodus_codegen_rust::{compile_rust_source, generate_rust, CrateType};
use blodus_hir::{lower_and_check, HirModule};
use blodus_parser::parse;

use crate::{
    build_executable, emit_object, object_file_extension, run_main_jit, run_main_jit_with_stdout,
    CompileMode, CraneliftError, JitProgram, JitValue, ObjectKind, CRATE_NAME,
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

fn run_with_cranelift_aot(hir: &HirModule, label: &str) -> std::process::Output {
    let obj = TempArtifact::new(label, &format!(".{}", object_file_extension()));
    let bin = TempArtifact::new(label, std::env::consts::EXE_SUFFIX);
    build_executable(hir, obj.path(), bin.path())
        .unwrap_or_else(|e| panic!("build_executable falló para {label}: {e}"));
    Command::new(bin.path())
        .output()
        .unwrap_or_else(|e| panic!("no se pudo ejecutar binario AOT {label}: {e}"))
}

fn normalize_newlines(s: &str) -> String {
    s.replace("\r\n", "\n")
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

#[test]
fn while_and_for_loops_including_empty_ranges_and_early_return() {
    let hir = build_hir(
        "loops.bld",
        r#"
fn sum_while(n: i64) -> i64 uses(none) {
    let mut i = 0;
    let mut acc = 0;
    while i < n {
        acc += i;
        i += 1;
    }
    return acc;
}

fn sum_for(start: i64, end: i64) -> i64 uses(none) {
    let mut acc: i64 = 0;
    for i in start..end {
        acc += i;
    }
    return acc;
}

fn early_return_loop(limit: i64) -> i64 uses(none) {
    for i in 0..100 {
        if i == limit {
            return i * 10;
        }
    }
    return -1;
}

fn eval_end_once() -> i64 uses(none) {
    let mut n: i64 = 4;
    let mut count: i64 = 0;
    for i in 0..n {
        n = 0;
        count += 1;
    }
    return count;
}

fn main() -> i64 uses(none) {
    return sum_while(6)
        + sum_for(3, 7)
        + sum_for(5, 5)
        + sum_for(10, 2)
        + early_return_loop(4)
        + eval_end_once();
}
"#,
    );

    // sum_while(6) = 15
    // sum_for(3, 7) = 3 + 4 + 5 + 6 = 18
    // sum_for(5, 5) = 0 (empty)
    // sum_for(10, 2) = 0 (start > end -> 0 iterations)
    // early_return_loop(4) = 40
    // eval_end_once() = 4
    // total = 77
    let jit = JitProgram::compile(&hir, CompileMode::Program).expect("compile jit");
    assert_eq!(
        jit.call("sum_for", &[5, 5]).unwrap(),
        Some(JitValue::Int(0))
    );
    assert_eq!(
        jit.call("sum_for", &[10, 2]).unwrap(),
        Some(JitValue::Int(0))
    );
    assert_eq!(jit.run_main().unwrap(), Some(JitValue::Int(77)));

    let aot_out = run_with_cranelift_aot(&hir, "loops_aot");
    assert!(aot_out.status.success());
    assert_eq!(
        normalize_newlines(&String::from_utf8_lossy(&aot_out.stdout)).trim(),
        "77"
    );
}

#[test]
fn arrays_slices_read_write_len_and_unannotated_inference() {
    let hir = build_hir(
        "arrays.bld",
        r#"
fn sum_slice(arr: read [i64]) -> i64 uses(none) {
    let mut acc = 0;
    for i in 0..len(arr) {
        acc += arr[i];
    }
    return acc;
}

fn find_first(arr: read [i64], target: i64) -> i64 uses(none) {
    let mut i = 0;
    while i < len(arr) {
        if arr[i] == target {
            return i;
        }
        i += 1;
    }
    return -1;
}

fn bump_at(arr: write [i64], idx: i64, delta: i64) uses(none) {
    arr[idx] += delta;
}

fn sum_i32_slice(arr: [i32]) -> i32 uses(none) {
    let mut s: i32 = 0;
    let n = len(arr);
    let mut i: i64 = 0;
    while i < n {
        s += arr[i];
        i += 1;
    }
    return s;
}

fn main() -> i64 uses(none) {
    let mut a = [10, 20, 30, 40];
    a[1] = 25;
    bump_at(a, 2, 5);
    let s1 = sum_slice(a);
    let s2 = sum_slice([1, 2, 3]);
    let idx = find_first(a, 35);
    let b: [i32] = [4, 5, 6];
    let s3 = sum_i32_slice(b);
    let mut u = 0;
    if s3 == 15 {
        u = 1;
    }
    return s1 + s2 + idx + u;
}
"#,
    );

    // a becomes [10, 25, 35, 40] -> s1 = 110
    // s2 = 6, idx = 2, u = 1 -> total = 119
    assert_eq!(run_main_jit(&hir).unwrap(), Some(JitValue::Int(119)));

    let aot_out = run_with_cranelift_aot(&hir, "arrays_aot");
    assert!(aot_out.status.success());
    assert_eq!(
        normalize_newlines(&String::from_utf8_lossy(&aot_out.stdout)).trim(),
        "119"
    );
}

#[test]
fn strings_and_screen_io_match_between_jit_and_aot() {
    let hir = build_hir(
        "screen_io.bld",
        r#"
fn greet(label: str, n: i32) uses(io) {
    print_str(label);
    print_str(": ");
    println_int(n);
}

fn main() uses(io) {
    let s: str = "Hola, Blodus!";
    println(s);
    println("");
    println();
    greet("valor", -42);
    print_int(0);
    print_str(" | ");
    let min_i64: i64 = -9223372036854775807 - 1;
    println_int(min_i64);
    let utf8_msg = "ñáéíóú";
    println(utf8_msg);
}
"#,
    );

    let expected_stdout = "Hola, Blodus!\n\n\nvalor: -42\n0 | -9223372036854775808\nñáéíóú\n";

    let (ret1, jit_stdout1) = run_main_jit_with_stdout(&hir).expect("jit with stdout 1");
    assert_eq!(ret1, None);
    assert_eq!(jit_stdout1, expected_stdout);

    // Verificar que no haya fuga de buffer entre ejecuciones consecutivas ni en `run_main`.
    let jit = JitProgram::compile(&hir, CompileMode::Program).expect("compile jit");
    assert_eq!(jit.run_main().unwrap(), None);
    let (ret2, jit_stdout2) = jit.run_main_with_stdout().expect("jit with stdout 2");
    assert_eq!(ret2, None);
    assert_eq!(jit_stdout2, expected_stdout);

    let aot_out = run_with_cranelift_aot(&hir, "screen_io_aot");
    assert!(
        aot_out.status.success(),
        "AOT failed: stderr={}",
        String::from_utf8_lossy(&aot_out.stderr)
    );
    let aot_stdout = normalize_newlines(&String::from_utf8_lossy(&aot_out.stdout));
    assert_eq!(aot_stdout, expected_stdout);
}

#[test]
fn module_qualified_calls_resolve_cleanly_alongside_builtins() {
    let hir = build_hir(
        "qualified_calls.bld",
        r#"
hot_module math {
    fn abs(x: i64) -> i64 uses(none) {
        if x < 0 { return -x; }
        return x;
    }
    fn clamp(x: i64, lo: i64, hi: i64) -> i64 uses(none) {
        return min(max(x, lo), hi);
    }
}

hot_module array {
    fn sum(arr: read [i64]) -> i64 uses(none) {
        let mut acc: i64 = 0;
        for i in 0..len(arr) {
            acc += arr[i];
        }
        return acc;
    }
}

hot_module io {
    fn write_line(msg: str) uses(io) {
        println(msg);
    }
    fn write_line_int(v: i64) uses(io) {
        println_int(v);
    }
}

fn main() -> i64 uses(io) {
    let xs = [1, 2, 3, 4];
    let total = array::sum(xs);
    let clamped = math::clamp(math::abs(-15), 0, 10);
    let b = abs(-3) + min(4, 9) + max(2, 5);
    io::write_line("ok");
    io::write_line_int(total + clamped + b);
    return total + clamped + b;
}
"#,
    );

    // total = 10, clamped = 10, b = 3 + 4 + 5 = 12 -> 32
    let (val, stdout) = run_main_jit_with_stdout(&hir).expect("jit qualified");
    assert_eq!(val, Some(JitValue::Int(32)));
    assert_eq!(stdout, "ok\n32\n");

    let aot_out = run_with_cranelift_aot(&hir, "qualified_aot");
    assert!(aot_out.status.success());
    // AOT ejecuta los `io::write_*` y además `define_c_entry_point` imprime el retorno (`32`).
    assert_eq!(
        normalize_newlines(&String::from_utf8_lossy(&aot_out.stdout)),
        "ok\n32\n32\n"
    );
}

#[test]
fn rejects_unsupported_returns_and_immutable_slice_writes() {
    let ret_str_hir = build_hir(
        "ret_str.bld",
        r#"
fn f() -> str uses(none) { return "hola"; }
"#,
    );
    assert!(matches!(
        JitProgram::compile(&ret_str_hir, CompileMode::Library),
        Err(CraneliftError::Unsupported(_))
    ));

    let ret_slice_hir = build_hir(
        "ret_slice.bld",
        r#"
fn f() -> [i64] uses(none) { return [1, 2]; }
"#,
    );
    assert!(matches!(
        JitProgram::compile(&ret_slice_hir, CompileMode::Library),
        Err(CraneliftError::Unsupported(_))
    ));

    let immut_local_slice = build_hir(
        "immut_slice.bld",
        r#"
fn f() -> i64 uses(none) {
    let a = [1, 2, 3];
    a[0] = 9;
    return a[0];
}
"#,
    );
    assert!(matches!(
        JitProgram::compile(&immut_local_slice, CompileMode::Library),
        Err(CraneliftError::Type(_))
    ));

    let read_param_slice = build_hir(
        "read_slice.bld",
        r#"
fn f(a: read [i64]) uses(none) {
    a[0] = 9;
}
"#,
    );
    assert!(matches!(
        JitProgram::compile(&read_param_slice, CompileMode::Library),
        Err(CraneliftError::Type(_))
    ));
}

#[test]
fn out_of_bounds_slice_access_traps_in_aot_subprocess() {
    let oob_high_hir = build_hir(
        "oob_high.bld",
        r#"
fn main() -> i64 uses(none) {
    let a = [10, 20, 30];
    return a[3];
}
"#,
    );
    let out_high = run_with_cranelift_aot(&oob_high_hir, "oob_high");
    assert!(
        !out_high.status.success(),
        "expected OOB high access to trap abnormally"
    );

    let oob_neg_hir = build_hir(
        "oob_neg.bld",
        r#"
fn main() -> i64 uses(none) {
    let a = [10, 20, 30];
    return a[-1];
}
"#,
    );
    let out_neg = run_with_cranelift_aot(&oob_neg_hir, "oob_neg");
    assert!(
        !out_neg.status.success(),
        "expected negative OOB access to trap abnormally"
    );
}
