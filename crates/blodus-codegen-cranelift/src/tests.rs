use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use blodus_codegen_rust::{compile_rust_source, generate_rust, CrateType};
use blodus_hir::{lower_and_check, HirModule};
use blodus_parser::parse;

use crate::{
    build_executable, compute_enum_layout, compute_struct_layout, compute_type_layout, emit_object,
    object_file_extension, run_main_jit, run_main_jit_with_stdout, CompileMode, CraneliftError,
    IrTy, JitProgram, JitValue, ObjectKind, ScalarTy, TypeLayout, CRATE_NAME,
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
    let struct_ok_hir = build_hir(
        "struct_ok.bld",
        r#"
type P = struct { x: i32 };
fn f(p: P) -> i32 uses(none) { return p.x; }
"#,
    );
    assert!(JitProgram::compile(&struct_ok_hir, CompileMode::Library).is_ok());

    let system_err_hir = build_hir(
        "system_err.bld",
        r#"
component Pos { x: i64 }
system move_sys(query: [read Pos]) uses(none) {
    parallel for e in query {
        let _x = e.Pos.x;
    }
}
"#,
    );
    assert!(matches!(
        JitProgram::compile(&system_err_hir, CompileMode::Library),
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
fn greeting() -> str uses(none) { return "hola"; }
fn main() -> i64 uses(io) {
    let s = greeting();
    println(s);
    return len(s);
}
"#,
    );
    let jit_str = JitProgram::compile(&ret_str_hir, CompileMode::Program).expect("compile ret_str");
    let (val, stdout) = jit_str.run_main_with_stdout().expect("run ret_str");
    assert_eq!(val, Some(JitValue::Int(4)));
    assert_eq!(stdout, "hola\n");
    assert!(matches!(
        jit_str.call("greeting", &[]),
        Err(CraneliftError::Unsupported(_))
    ));

    let ret_slice_parsed = parse(
        "ret_slice.bld",
        r#"
fn f() -> [i64] uses(none) { return [1, 2]; }
"#,
    );
    assert!(ret_slice_parsed.is_ok());
    let ret_slice_checked = lower_and_check(&ret_slice_parsed.program);
    assert!(
        ret_slice_checked
            .diagnostics
            .iter()
            .any(|d| d.code == "E3008"),
        "expected HIR E3008 for escaping stack slice, got {:?}",
        ret_slice_checked.diagnostics
    );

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

#[test]
fn type_layout_calculates_uniform_8byte_offsets_and_enum_payload() {
    let hir = build_hir(
        "layout.bld",
        r#"
struct Inner {
    flag: bool,
    val: i32,
}

struct Outer {
    inner: Inner,
    label: str,
    items: [i32],
    tail: i64,
}

enum Event {
    Ping,
    Code(i32),
    Data(Inner, str),
}

fn main() -> i64 uses(none) { return 0; }
"#,
    );

    let inner_id = blodus_hir::NodeId::from("Inner");
    let inner_layout = compute_struct_layout(&inner_id, &hir).expect("Inner layout");
    assert_eq!(inner_layout.align, 8);
    assert_eq!(inner_layout.size, 16);
    assert_eq!(inner_layout.fields[0].offset, 0);
    assert_eq!(inner_layout.fields[1].offset, 8);

    let outer_id = blodus_hir::NodeId::from("Outer");
    let outer_layout = compute_struct_layout(&outer_id, &hir).expect("Outer layout");
    assert_eq!(outer_layout.align, 8);
    // Inner(16) + str(16) + [i32](16) + i64(8) = 56
    assert_eq!(outer_layout.size, 56);
    assert_eq!(outer_layout.fields[0].offset, 0);
    assert_eq!(outer_layout.fields[1].offset, 16);
    assert_eq!(outer_layout.fields[2].offset, 32);
    assert_eq!(outer_layout.fields[3].offset, 48);

    let event_id = blodus_hir::NodeId::from("Event");
    let event_layout = compute_enum_layout(&event_id, &hir).expect("Event layout");
    assert_eq!(event_layout.align, 8);
    // tag(8) + max_payload(Inner(16) + str(16) = 32) = 40
    assert_eq!(event_layout.size, 40);
    assert_eq!(event_layout.variants[0].tag, 0);
    assert!(event_layout.variants[0].fields.is_empty());
    assert_eq!(event_layout.variants[1].tag, 1);
    assert_eq!(event_layout.variants[1].fields[0].0, 0);
    assert_eq!(event_layout.variants[2].tag, 2);
    assert_eq!(event_layout.variants[2].fields[0].0, 0);
    assert_eq!(event_layout.variants[2].fields[1].0, 16);

    assert!(matches!(
        compute_type_layout(&IrTy::Scalar(ScalarTy::Bool), &hir).unwrap(),
        TypeLayout::Scalar { size: 8, align: 8 }
    ));
    assert!(matches!(
        compute_type_layout(&IrTy::Str, &hir).unwrap(),
        TypeLayout::Fat { size: 16, align: 8 }
    ));
}

#[test]
fn structs_nested_field_mutation_value_copy_and_sret_jit_and_aot() {
    let hir = build_hir(
        "structs.bld",
        r#"
struct Inner {
    a: i32,
    ok: bool,
}

struct Outer {
    inner: Inner,
    label: str,
    count: i64,
}

fn make_outer(a: i32, count: i64, label: str) -> Outer uses(none) {
    return Outer {
        inner: Inner { a: a, ok: a > 0 },
        label: label,
        count: count,
    };
}

fn bump_by_value(o_in: Outer) -> i64 uses(none) {
    let mut o = o_in;
    o.inner.a += 100;
    o.count += 50;
    return o.count;
}

fn bump_in_place(o: write Outer, delta: i32) uses(none) {
    o.inner.a += delta;
    o.count += 1;
}

fn main() -> i64 uses(io) {
    let mut o = make_outer(10, 5, "alpha");
    let copy = o;
    o.inner.a = 22;
    o.count += 3;

    let mut via_val = bump_by_value(copy);
    // `copy` must stay isolated from `bump_by_value` and `o` mutations.
    bump_in_place(o, 8);
    // Now o.inner.a = 30, o.count = 9; copy.inner.a = 10, copy.count = 5; via_val = 55.
    let direct_read = make_outer(7, 2, "beta").inner.a;
    println(o.label);
    let mut ok_bonus = 0;
    if copy.inner.ok {
        ok_bonus = 1;
    }
    via_val += o.count + copy.count + ok_bonus;
    let total = via_val + 1000;
    println_int(direct_read);
    return total + 100;
}
"#,
    );

    // via_val = 55 + 9 + 5 + 1 = 70 -> total = 1070 -> ret = 1170
    // direct_read = 7, o.label = "alpha"
    let (val, stdout) = run_main_jit_with_stdout(&hir).expect("jit structs");
    assert_eq!(val, Some(JitValue::Int(1170)));
    assert_eq!(stdout, "alpha\n7\n");

    let aot_out = run_with_cranelift_aot(&hir, "structs_aot");
    assert!(
        aot_out.status.success(),
        "AOT failed: stderr={}",
        String::from_utf8_lossy(&aot_out.stderr)
    );
    assert_eq!(
        normalize_newlines(&String::from_utf8_lossy(&aot_out.stdout)),
        "alpha\n7\n1170\n"
    );
}

#[test]
fn enums_unit_payload_match_expr_and_stmt_jit_and_aot() {
    let hir = build_hir(
        "enums_match.bld",
        r#"
enum Mode {
    Fast,
    Safe,
}

struct Point {
    x: i64,
    y: i64,
}

enum Event {
    Ping,
    Value(i32),
    Pair(i64, i64),
    Moved(Point),
    Tagged(str, [i64]),
}

fn make_event(kind: i64, items: read [i64]) -> Event uses(none) {
    return match kind {
        0 => Event::Ping,
        1 => Event::Value(-7),
        2 => Event::Pair(12, 30),
        3 => Event::Moved(Point { x: 4, y: 9 }),
        _ => Event::Tagged("ev", items),
    };
}

fn eval_event(ev: Event) -> i64 uses(none) {
    let bonus = match ev {
        Event::Ping => { return 100; }
        Event::Value(v) => {
            let mut acc: i64 = 0;
            if v < 0 {
                acc = -10;
            }
            return acc;
        }
        Event::Pair(a, b) => a + b,
        Event::Moved(p) => p.x + 1 + p.y,
        Event::Tagged(label, nums) => len(label) + nums[0] + nums[2],
    };
    return bonus + 1;
}

fn log_event(ev: Event) uses(io) {
    match ev {
        Event::Ping => println("ping"),
        Event::Value(v) => {
            print_str("val=");
            println_int(v);
        }
        Event::Pair(a, b) => println_int(a * b),
        Event::Moved(p) => println_int(p.x + p.y),
        Event::Tagged(label, nums) => {
            print_str(label);
            print_str(":");
            println_int(len(nums));
        }
    }
}

fn classify_int_and_bool(n: i64, flag: bool) -> i64 uses(none) {
    let a = match n {
        -5 => 50,
        0 => 10,
        _ => 1,
    };
    let b = match flag {
        true => 2,
        false => 0,
    };
    return a + b;
}

fn main() -> i64 uses(io) {
    let m1 = Mode::Fast;
    let m2 = Mode::Safe;
    let mut eq_score: i64 = 0;
    if m1 == Mode::Fast && m1 != m2 {
        eq_score = 5;
    }

    let items = [1, 2, 3];
    let e0 = make_event(0, items);
    let e1 = make_event(1, items);
    let e2 = make_event(2, items);
    let e3 = make_event(3, items);
    let e4 = make_event(4, items);

    log_event(e0);
    log_event(e1);
    log_event(e2);
    log_event(e3);
    log_event(e4);

    // eval: 100 + (-10) + 43 + 15 + 7 = 155
    // eq_score = 5
    // classify(-5, true) = 52
    return eq_score
        + eval_event(e0)
        + eval_event(e1)
        + eval_event(e2)
        + eval_event(e3)
        + eval_event(e4)
        + classify_int_and_bool(-5, true);
}
"#,
    );

    // 5 + 155 + 52 = 212
    let expected_stdout = "ping\nval=-7\n360\n13\nev:3\n";
    let (val, stdout) = run_main_jit_with_stdout(&hir).expect("jit enums_match");
    assert_eq!(val, Some(JitValue::Int(212)));
    assert_eq!(stdout, expected_stdout);

    let aot_out = run_with_cranelift_aot(&hir, "enums_match_aot");
    assert!(
        aot_out.status.success(),
        "AOT failed: stderr={}",
        String::from_utf8_lossy(&aot_out.stderr)
    );
    assert_eq!(
        normalize_newlines(&String::from_utf8_lossy(&aot_out.stdout)),
        format!("{expected_stdout}212\n")
    );
}

#[test]
fn non_scalar_slices_struct_enum_str_work_in_jit_and_aot() {
    let hir = build_hir(
        "agg_slices.bld",
        r#"
struct Point {
    x: i64,
    y: i64,
}

enum Op {
    Add(i64),
    Mul(i64),
}

fn apply_all(pts: read [Point], ops: read [Op]) -> i64 uses(none) {
    let mut acc: i64 = 0;
    for i in 0..len(pts) {
        let p = pts[i];
        acc += p.x + p.y;
    }
    for i in 0..len(ops) {
        let step = match ops[i] {
            Op::Add(v) => v,
            Op::Mul(v) => v * 2,
        };
        acc += step;
    }
    return acc;
}

fn main() -> i64 uses(io) {
    let mut pts = [Point { x: 1, y: 2 }, Point { x: 3, y: 4 }];
    pts[1].x = 10;
    let ops = [Op::Add(5), Op::Mul(3)];
    let labels = ["uno", "dos"];
    println(labels[1]);
    return apply_all(pts, ops) + len(labels);
}
"#,
    );

    // pts = [(1,2), (10,4)] -> 17; ops = 5 + 6 = 11; len(labels) = 2 -> 30
    let (val, stdout) = run_main_jit_with_stdout(&hir).expect("jit non_scalar_slices");
    assert_eq!(val, Some(JitValue::Int(30)));
    assert_eq!(stdout, "dos\n");

    let aot_out = run_with_cranelift_aot(&hir, "agg_slices_aot");
    assert!(aot_out.status.success());
    assert_eq!(
        normalize_newlines(&String::from_utf8_lossy(&aot_out.stdout)),
        "dos\n30\n"
    );
}

#[test]
fn rejects_aggregate_main_direct_aggregate_jit_call_and_immut_struct_write() {
    let main_struct_hir = build_hir(
        "main_struct.bld",
        r#"
struct Point { x: i64 }
fn main() -> Point uses(none) {
    return Point { x: 1 };
}
"#,
    );
    assert!(matches!(
        run_main_jit(&main_struct_hir),
        Err(CraneliftError::Unsupported(_))
    ));
    assert!(matches!(
        emit_object(&main_struct_hir, ObjectKind::Executable),
        Err(CraneliftError::Unsupported(_))
    ));

    let helper_hir = build_hir(
        "helper_agg.bld",
        r#"
struct Point { x: i64 }
fn make_point(x: i64) -> Point uses(none) {
    return Point { x: x };
}
fn main() -> i64 uses(none) {
    return make_point(42).x;
}
"#,
    );
    let jit = JitProgram::compile(&helper_hir, CompileMode::Program).expect("compile jit");
    assert_eq!(jit.run_main().expect("run_main"), Some(JitValue::Int(42)));
    assert!(matches!(
        jit.call("make_point", &[42]),
        Err(CraneliftError::Unsupported(_))
    ));

    // Bypass HIR typecheck via `lower_program` to confirm Cranelift itself enforces struct mutability.
    let parsed = parse(
        "immut_struct_write.bld",
        r#"
struct Point { x: i64 }
fn f() -> i64 uses(none) {
    let p = Point { x: 1 };
    p.x = 2;
    return p.x;
}
"#,
    );
    assert!(parsed.is_ok());
    let lowered = blodus_hir::lower_program(&parsed.program);
    assert!(matches!(
        JitProgram::compile(&lowered.module, CompileMode::Library),
        Err(CraneliftError::Type(_))
    ));

    let main_str_hir = build_hir(
        "main_str.bld",
        r#"
fn main() -> str uses(none) { return "nope"; }
"#,
    );
    assert!(matches!(
        run_main_jit(&main_str_hir),
        Err(CraneliftError::Unsupported(_))
    ));
    assert!(matches!(
        emit_object(&main_str_hir, ObjectKind::Executable),
        Err(CraneliftError::Unsupported(_))
    ));
}

#[test]
fn arena_alloc_growth_sret_and_early_return_jit_and_aot() {
    let hir = build_hir(
        "arena_sret.bld",
        r#"
struct Bundle {
    label: str,
    nums: [i64],
}

enum Packet {
    Empty,
    Payload(str, [i64]),
}

fn make_str(a: Arena, prefix: str, suffix: str) -> str uses(alloc) {
    let cloned = arena_clone_str(a, prefix);
    return arena_concat_str(a, cloned, suffix);
}

fn make_nums(a: Arena, count: i64, start: i64) -> [i64] uses(alloc) {
    let mut xs = arena_alloc_array(a, count, 0);
    for i in 0..count {
        xs[i] = start + i * 2;
    }
    return xs;
}

fn build_bundle(outer: Arena, trigger: bool, tag: str) -> Bundle uses(alloc) {
    arena scratch(16) {
        let tmp = arena_concat_str(scratch, "tmp:", tag);
        let scratch_arr = arena_alloc_array(scratch, 12, 7);
        if trigger && len(tmp) > 0 && scratch_arr[0] == 7 {
            let out_s = arena_concat_str(outer, tag, "-early");
            let out_arr = make_nums(outer, 6, 10);
            return Bundle { label: out_s, nums: out_arr };
        }
    }
    let fallback_s = make_str(outer, tag, "-late");
    let fallback_arr = make_nums(outer, 4, 1);
    return Bundle { label: fallback_s, nums: fallback_arr };
}

fn build_packet(a: Arena, empty: bool) -> Packet uses(alloc) {
    if empty {
        return Packet::Empty;
    }
    let msg = arena_concat_str(a, "pkt:", "ok");
    let data = make_nums(a, 5, 100);
    return Packet::Payload(msg, data);
}

fn main() -> i64 uses(io, alloc) {
    let mut total: i64 = 0;
    arena a(24) {
        // Force growth past 24-byte initial chunk capacity across strings and arrays.
        let b1 = build_bundle(a, true, "alpha");
        let b2 = build_bundle(a, false, "beta");
        println(b1.label);
        println(b2.label);

        for i in 0..len(b1.nums) {
            total += b1.nums[i];
        }
        for i in 0..len(b2.nums) {
            total += b2.nums[i];
        }

        let p = build_packet(a, false);
        match p {
            Packet::Empty => {}
            Packet::Payload(s, xs) => {
                println(s);
                for i in 0..len(xs) {
                    total += xs[i];
                }
            }
        }

        let p_empty = build_packet(a, true);
        match p_empty {
            Packet::Empty => println("empty"),
            Packet::Payload(s, _) => println(s),
        }
    }
    return total;
}
"#,
    );

    // b1.nums: [10, 12, 14, 16, 18, 20] -> sum = 90
    // b2.nums: [1, 3, 5, 7] -> sum = 16
    // p.data: [100, 102, 104, 106, 108] -> sum = 520
    // total = 90 + 16 + 520 = 626
    let expected_stdout = "alpha-early\nbeta-late\npkt:ok\nempty\n";

    let jit = JitProgram::compile(&hir, CompileMode::Program).expect("compile arena jit");
    let (val, stdout) = jit.run_main_with_stdout().expect("run arena jit");
    assert_eq!(val, Some(JitValue::Int(626)));
    assert_eq!(stdout, expected_stdout);
    assert!(matches!(
        jit.call("make_str", &[0, 0, 0, 0, 0]),
        Err(CraneliftError::Unsupported(_))
    ));

    let aot_out = run_with_cranelift_aot(&hir, "arena_sret_aot");
    assert!(
        aot_out.status.success(),
        "AOT arena failed: stderr={}",
        String::from_utf8_lossy(&aot_out.stderr)
    );
    assert_eq!(
        normalize_newlines(&String::from_utf8_lossy(&aot_out.stdout)),
        format!("{expected_stdout}626\n")
    );
}

#[test]
fn arena_alloc_array_negative_len_traps_in_aot_subprocess() {
    let neg_len_hir = build_hir(
        "arena_neg_len.bld",
        r#"
fn main() -> i64 uses(alloc) {
    arena a {
        let xs = arena_alloc_array(a, -3, 1);
        return len(xs);
    }
    return 0;
}
"#,
    );
    let out = run_with_cranelift_aot(&neg_len_hir, "arena_neg_len");
    assert!(
        !out.status.success(),
        "expected negative arena_alloc_array length to trap abnormally"
    );
}

#[test]
fn option_and_result_layouts_follow_uniform_8byte_enum_abi() {
    let hir = build_hir(
        "opt_res_layout.bld",
        r#"
struct Pair {
    a: i64,
    b: str,
}

enum Kind {
    Zero,
    One(i64),
}

fn main() -> i64 uses(none) { return 0; }
"#,
    );

    let pair_ty = IrTy::Struct(blodus_hir::NodeId::from("Pair"));
    let kind_ty = IrTy::Enum(blodus_hir::NodeId::from("Kind"));

    let opt_i64 = IrTy::Option(Box::new(IrTy::Scalar(ScalarTy::I64)));
    assert!(opt_i64.is_aggregate());
    assert!(opt_i64.is_sret_return());
    match compute_type_layout(&opt_i64, &hir).unwrap() {
        TypeLayout::Enum(e) => {
            assert_eq!(e.align, 8);
            assert_eq!(e.size, 16);
            assert_eq!(e.variants[0].tag, 0);
            assert!(e.variants[0].fields.is_empty());
            assert_eq!(e.variants[1].tag, 1);
            assert_eq!(e.variants[1].fields[0].0, 0);
        }
        other => panic!("expected Enum layout for Option<i64>, got {other:?}"),
    }

    let opt_bool = IrTy::Option(Box::new(IrTy::Scalar(ScalarTy::Bool)));
    assert_eq!(compute_type_layout(&opt_bool, &hir).unwrap().size(), 16);

    let opt_str = IrTy::Option(Box::new(IrTy::Str));
    assert_eq!(compute_type_layout(&opt_str, &hir).unwrap().size(), 24);

    // Pair = i64(8) + str(16) = 24 -> Option<Pair> = 8 + 24 = 32
    let opt_pair = IrTy::Option(Box::new(pair_ty.clone()));
    assert_eq!(compute_type_layout(&opt_pair, &hir).unwrap().size(), 32);

    // Kind = tag(8) + i64(8) = 16 -> Option<Kind> = 8 + 16 = 24
    let opt_kind = IrTy::Option(Box::new(kind_ty.clone()));
    assert_eq!(compute_type_layout(&opt_kind, &hir).unwrap().size(), 24);

    // Result<i32, str> = tag(8) + max(8, 16) = 24
    let res_i32_str = IrTy::Result(Box::new(IrTy::Scalar(ScalarTy::I32)), Box::new(IrTy::Str));
    assert!(res_i32_str.is_aggregate());
    assert!(res_i32_str.is_sret_return());
    match compute_type_layout(&res_i32_str, &hir).unwrap() {
        TypeLayout::Enum(e) => {
            assert_eq!(e.align, 8);
            assert_eq!(e.size, 24);
            assert_eq!(e.variants[0].name, "Ok");
            assert_eq!(e.variants[0].tag, 0);
            assert_eq!(e.variants[1].name, "Err");
            assert_eq!(e.variants[1].tag, 1);
        }
        other => panic!("expected Enum layout for Result<i32, str>, got {other:?}"),
    }

    // Result<[i64], i64> = tag(8) + max(16, 8) = 24
    let res_slice_i64 = IrTy::Result(
        Box::new(IrTy::Slice(Box::new(IrTy::Scalar(ScalarTy::I64)))),
        Box::new(IrTy::Scalar(ScalarTy::I64)),
    );
    assert_eq!(
        compute_type_layout(&res_slice_i64, &hir).unwrap().size(),
        24
    );

    // Result<Pair, Kind> = tag(8) + max(24, 16) = 32
    let res_pair_kind = IrTy::Result(Box::new(pair_ty), Box::new(kind_ty));
    assert_eq!(
        compute_type_layout(&res_pair_kind, &hir).unwrap().size(),
        32
    );

    let ptr_ty = cranelift_codegen::ir::types::I64;
    assert_eq!(
        crate::types::slice_elem_stride(&opt_i64, &hir, ptr_ty).unwrap(),
        16
    );
    assert_eq!(
        crate::types::slice_elem_stride(&res_i32_str, &hir, ptr_ty).unwrap(),
        24
    );
}

#[test]
fn option_and_result_payloads_short_qualified_match_and_inference_jit_and_aot() {
    let hir = build_hir(
        "opt_res_all.bld",
        r#"
struct Item {
    id: i64,
    label: str,
}

enum Status {
    Idle,
    Active(i64),
}

fn opt_bool(flag: bool) -> Option<bool> uses(none) {
    if flag {
        return Option::Some(true);
    }
    return Option::None;
}

fn opt_str(give: bool) -> Option<str> uses(none) {
    if give {
        return Some("hola");
    }
    return None;
}

fn opt_slice(give: bool, xs: read [i64]) -> Option<[i64]> uses(none) {
    if give {
        return Some(xs);
    }
    return None;
}

fn opt_struct(give: bool) -> Option<Item> uses(none) {
    if give {
        return Some(Item { id: 77, label: "item" });
    }
    return None;
}

fn opt_enum(give: bool) -> Option<Status> uses(none) {
    if give {
        return Some(Status::Active(15));
    }
    return Some(Status::Idle);
}

fn res_struct_enum(ok: bool) -> Result<Item, Status> uses(none) {
    if ok {
        return Result::Ok(Item { id: 9, label: "ok" });
    }
    return Result::Err(Status::Active(404));
}

fn shadowing_check() -> i64 uses(none) {
    let None = 100;
    return None + 5;
}

fn main() -> i64 uses(io) {
    let mut score: i64 = 0;

    // Unannotated partial local inference across assignments & match arms.
    let mut partial_opt = None;
    partial_opt = Some(12);
    match partial_opt {
        Some(v) => { score += v; }
        None => {}
    }

    let mut partial_res = Ok(8);
    partial_res = Err("err");
    match partial_res {
        Ok(v) => { score += v; }
        Err(msg) => {
            println(msg);
            score += str_len(msg);
        }
    }

    let match_opt = match true {
        true => Some(4),
        false => None,
    };
    score += match match_opt {
        Option::Some(v) => v,
        Option::None => 0,
    };

    let match_res = match false {
        true => Ok(10),
        false => Err("no"),
    };
    score += match match_res {
        Result::Ok(v) => v,
        Result::Err(e) => str_len(e),
    };

    // Slice of Option<i64> with write update.
    let mut opts: [Option<i64>] = [None, Some(30)];
    opts[0] = Some(10);
    for i in 0..len(opts) {
        score += match opts[i] {
            Some(x) => x,
            None => 0,
        };
    }

    match opt_bool(true) {
        Some(b) => {
            if b { score += 1; }
        }
        None => {}
    }
    match opt_str(true) {
        Option::Some(s) => {
            println(s);
            score += str_len(s);
        }
        Option::None => {}
    }
    let nums = [5, 6, 7];
    score += match opt_slice(true, nums) {
        Some(xs) => xs[0] + xs[2],
        None => 0,
    };
    score += match opt_struct(true) {
        Some(it) => it.id,
        None => 0,
    };
    score += match opt_enum(true) {
        Some(st) => match st {
            Status::Idle => 1,
            Status::Active(n) => n,
        },
        None => 0,
    };
    score += match res_struct_enum(false) {
        Ok(it) => it.id,
        Err(st) => match st {
            Status::Idle => 0,
            Status::Active(code) => code,
        },
    };
    score += shadowing_check();
    return score;
}
"#,
    );

    // 12 + 3 + 4 + 2 + (10 + 30) + 1 + 4 + 12 + 77 + 15 + 404 + 105 = 679
    let expected_stdout = "err\nhola\n";
    let (val, stdout) = run_main_jit_with_stdout(&hir).expect("jit opt_res_all");
    assert_eq!(val, Some(JitValue::Int(679)));
    assert_eq!(stdout, expected_stdout);

    let aot_out = run_with_cranelift_aot(&hir, "opt_res_all_aot");
    assert!(
        aot_out.status.success(),
        "AOT opt_res_all failed: stderr={}",
        String::from_utf8_lossy(&aot_out.stderr)
    );
    assert_eq!(
        normalize_newlines(&String::from_utf8_lossy(&aot_out.stdout)),
        format!("{expected_stdout}679\n")
    );
}

#[test]
fn try_operator_happy_path_early_return_and_differing_payload_sizes_jit_and_aot() {
    let hir = build_hir(
        "try_ops.bld",
        r#"
struct BigPayload {
    a: i64,
    b: i64,
    c: i64,
}

struct RichErr {
    code: i64,
    msg: str,
}

fn find_val(ok: bool) -> Option<i64> uses(none) {
    if ok {
        return Some(25);
    }
    return None;
}

fn add_opts(a_ok: bool, b_ok: bool) -> Option<i64> uses(none) {
    let x = find_val(a_ok)?;
    let y = find_val(b_ok)?;
    return Some(x + y);
}

fn make_slice_res(ok: bool, xs: read [i64]) -> Result<[i64], i64> uses(none) {
    if ok {
        return Ok(xs);
    }
    return Err(-77);
}

fn make_big_res(ok: bool) -> Result<BigPayload, i64> uses(none) {
    if ok {
        return Ok(BigPayload { a: 10, b: 20, c: 30 });
    }
    return Err(-88);
}

// Inner Result<[i64], i64> (24 bytes) & Result<BigPayload, i64> (32 bytes)
// propagated inside Result<i32, i64> (16 bytes) where payload sizes differ!
fn sum_with_smaller_return(use_slice_ok: bool, use_big_ok: bool, xs: read [i64]) -> Result<i32, i64> uses(none) {
    let guard_before: i64 = 123456;
    let s = make_slice_res(use_slice_ok, xs)?;
    let b = make_big_res(use_big_ok)?;
    let guard_after: i64 = 654321;
    if guard_before != 123456 || guard_after != 654321 {
        return Err(-999);
    }
    let total: i64 = s[0] + s[1] + b.a + b.b + b.c;
    let out: i32 = 100 + 5;
    if total == 70 {
        return Ok(out);
    }
    return Ok(1);
}

fn inner_rich(ok: bool) -> Result<i32, RichErr> uses(none) {
    if ok {
        return Ok(40);
    }
    return Err(RichErr { code: 500, msg: "boom" });
}

fn outer_rich(ok: bool) -> Result<i64, RichErr> uses(none) {
    let v = inner_rich(ok)?;
    if v == 40 {
        return Ok(80);
    }
    return Ok(0);
}

fn main() -> i64 uses(io) {
    let mut acc: i64 = 0;
    acc += match add_opts(true, true) {
        Some(v) => v,
        None => 0,
    };
    acc += match add_opts(true, false) {
        Some(v) => v,
        None => 9,
    };

    let xs = [4, 6];
    acc += match sum_with_smaller_return(true, true, xs) {
        Ok(v) => 1000 + 5,
        Err(e) => e,
    };
    acc += match sum_with_smaller_return(false, true, xs) {
        Ok(_) => 0,
        Err(e) => e,
    };
    acc += match sum_with_smaller_return(true, false, xs) {
        Ok(_) => 0,
        Err(e) => e,
    };

    acc += match outer_rich(true) {
        Ok(v) => v,
        Err(r) => r.code,
    };
    let r_err = outer_rich(false);
    match r_err {
        Ok(v) => { acc += v; }
        Err(r) => {
            println(r.msg);
            acc += r.code;
        }
    }

    return acc;
}
"#,
    );

    // 50 + 9 + 1005 + (-77) + (-88) + 80 + 500 = 1479
    let expected_stdout = "boom\n";
    let (val, stdout) = run_main_jit_with_stdout(&hir).expect("jit try_ops");
    assert_eq!(val, Some(JitValue::Int(1479)));
    assert_eq!(stdout, expected_stdout);

    let aot_out = run_with_cranelift_aot(&hir, "try_ops_aot");
    assert!(
        aot_out.status.success(),
        "AOT try_ops failed: stderr={}",
        String::from_utf8_lossy(&aot_out.stderr)
    );
    assert_eq!(
        normalize_newlines(&String::from_utf8_lossy(&aot_out.stdout)),
        format!("{expected_stdout}1479\n")
    );
}

#[test]
fn try_operator_early_return_frees_active_arenas_deterministically() {
    use std::sync::atomic::{AtomicIsize, Ordering as AtomicOrdering};

    static LIVE_ARENAS: AtomicIsize = AtomicIsize::new(0);
    static TOTAL_CREATED: AtomicIsize = AtomicIsize::new(0);

    extern "C" fn tracked_arena_new(cap: i64) -> *mut u8 {
        let ptr = crate::jit::blodus_rt_arena_new(cap);
        if !ptr.is_null() {
            LIVE_ARENAS.fetch_add(1, AtomicOrdering::SeqCst);
            TOTAL_CREATED.fetch_add(1, AtomicOrdering::SeqCst);
        }
        ptr
    }

    extern "C" fn tracked_arena_free(ptr: *mut u8) {
        if !ptr.is_null() {
            LIVE_ARENAS.fetch_sub(1, AtomicOrdering::SeqCst);
        }
        crate::jit::blodus_rt_arena_free(ptr);
    }

    let hir = build_hir(
        "try_arena_cleanup.bld",
        r#"
fn maybe_num(ok: bool) -> Option<i64> uses(none) {
    if ok { return Some(10); }
    return None;
}

fn res_num(ok: bool) -> Result<i64, i64> uses(none) {
    if ok { return Ok(20); }
    return Err(-42);
}

fn run_opt_in_nested_arenas(first_ok: bool, second_ok: bool) -> Option<i64> uses(alloc) {
    arena outer(64) {
        let _s = arena_concat_str(outer, "a", "b");
        arena inner(64) {
            let x = maybe_num(first_ok)?;
            // `inner` and `outer` must stay alive after happy `?`:
            let arr = arena_alloc_array(inner, 3, x);
            let y = maybe_num(second_ok)?;
            return Some(arr[0] + arr[2] + y);
        }
    }
    return None;
}

fn run_res_in_nested_arenas(ok: bool) -> Result<i64, i64> uses(alloc) {
    arena a(64) {
        let _cloned = arena_clone_str(a, "keep");
        arena b(64) {
            let v = res_num(ok)?;
            let buf = arena_alloc_array(b, 4, v);
            return Ok(buf[0] + buf[3]);
        }
    }
    return Err(-1);
}

fn main() -> i64 uses(alloc) {
    let mut sum: i64 = 0;
    sum += match run_opt_in_nested_arenas(false, true) {
        Some(v) => v,
        None => 1,
    };
    sum += match run_opt_in_nested_arenas(true, false) {
        Some(v) => v,
        None => 2,
    };
    sum += match run_opt_in_nested_arenas(true, true) {
        Some(v) => v,
        None => 0,
    };
    sum += match run_res_in_nested_arenas(false) {
        Ok(v) => v,
        Err(e) => e,
    };
    sum += match run_res_in_nested_arenas(true) {
        Ok(v) => v,
        Err(e) => e,
    };
    return sum;
}
"#,
    );

    LIVE_ARENAS.store(0, AtomicOrdering::SeqCst);
    TOTAL_CREATED.store(0, AtomicOrdering::SeqCst);

    let mut reg = crate::RuntimeRegistry::with_default_symbols();
    reg.register(crate::RuntimeSymbol {
        name: "blodus_arena_new",
        symbol: "blodus_rt_arena_new",
        params: vec![IrTy::Scalar(ScalarTy::I64)],
        ret: Some(ScalarTy::Usize),
        jit_address: Some(tracked_arena_new as *const u8),
    });
    reg.register(crate::RuntimeSymbol {
        name: "blodus_arena_free",
        symbol: "blodus_rt_arena_free",
        params: vec![IrTy::Arena],
        ret: None,
        jit_address: Some(tracked_arena_free as *const u8),
    });

    let jit = JitProgram::compile_with_runtime(&hir, CompileMode::Program, &reg)
        .expect("compile tracked arena jit");
    let ret = jit.run_main().expect("run tracked arena jit");
    // 1 + 2 + 30 + (-42) + 40 = 31
    assert_eq!(ret, Some(JitValue::Int(31)));
    assert_eq!(
        TOTAL_CREATED.load(AtomicOrdering::SeqCst),
        10,
        "expected 5 calls x 2 nested arenas = 10 arenas created"
    );
    assert_eq!(
        LIVE_ARENAS.load(AtomicOrdering::SeqCst),
        0,
        "all arenas must be freed deterministically on early `?` returns"
    );

    let aot_out = run_with_cranelift_aot(&hir, "try_arena_cleanup_aot");
    assert!(aot_out.status.success());
    assert_eq!(
        normalize_newlines(&String::from_utf8_lossy(&aot_out.stdout)).trim(),
        "31"
    );
}

#[test]
fn string_builtins_len_eq_starts_with_jit_and_aot() {
    let hir = build_hir(
        "str_builtins.bld",
        r#"
fn main() -> i64 uses(alloc) {
    let mut score: i64 = 0;

    if str_len("") == 0 { score += 1; }
    if str_len("blodus") == 6 { score += 2; }
    if str_len("ñ") == 2 { score += 4; }

    if str_eq("", "") { score += 8; }
    if str_eq("abc", "abc") { score += 16; }
    if !str_eq("abc", "abd") { score += 32; }
    if !str_eq("ab", "abc") { score += 64; }

    if str_starts_with("blodus-v0.3", "") { score += 128; }
    if str_starts_with("blodus-v0.3", "blodus") { score += 256; }
    if !str_starts_with("hi", "hello") { score += 512; }
    if !str_starts_with("blodus", "blodux") { score += 1024; }

    arena a {
        let joined = arena_concat_str(a, "std/", "string");
        let cloned = arena_clone_str(a, "std/string");
        if str_len(joined) == 10 && str_eq(joined, cloned) && str_starts_with(joined, "std/") {
            score += 2048;
        }
    }

    return score;
}
"#,
    );

    // 1 + 2 + 4 + 8 + 16 + 32 + 64 + 128 + 256 + 512 + 1024 + 2048 = 4095
    assert_eq!(run_main_jit(&hir).unwrap(), Some(JitValue::Int(4095)));

    let aot_out = run_with_cranelift_aot(&hir, "str_builtins_aot");
    assert!(aot_out.status.success());
    assert_eq!(
        normalize_newlines(&String::from_utf8_lossy(&aot_out.stdout)).trim(),
        "4095"
    );
}
