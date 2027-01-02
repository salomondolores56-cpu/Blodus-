use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use blodus_codegen_cranelift::{
    build_executable, object_file_extension, run_main_jit, run_main_jit_with_stdout, JitValue,
};
use blodus_codegen_rust::{compile_rust_source, generate_rust, CrateType};
use blodus_hir::lower_and_check;
use blodus_parser::parse;

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Self {
        let seq = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "blodus_cl_equiv_{label}_{}_{}",
            std::process::id(),
            seq
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn normalize_newlines(s: &str) -> String {
    s.replace("\r\n", "\n")
}

fn assert_program_equivalence(
    label: &str,
    src: &str,
    expected_ret: Option<JitValue>,
    expected_stdout: &str,
) {
    let parsed = parse(format!("{label}.bld"), src);
    assert!(
        parsed.is_ok(),
        "{label} parse errors: {:?}",
        parsed.diagnostics
    );
    let hir = lower_and_check(&parsed.program);
    assert!(hir.is_ok(), "{label} hir errors: {:?}", hir.diagnostics);

    // (a) Cranelift JIT
    let (jit_ret, jit_stdout) =
        run_main_jit_with_stdout(&hir.module).expect("run_main_jit_with_stdout");
    assert_eq!(jit_ret, expected_ret, "{label}: JIT return mismatch");
    assert_eq!(jit_stdout, expected_stdout, "{label}: JIT stdout mismatch");
    let jit_combined = match jit_ret {
        Some(v) => format!("{jit_stdout}{v}\n"),
        None => jit_stdout.clone(),
    };

    // (b) Cranelift AOT object + native link
    let dir = TempDirGuard::new(label);
    let obj_path = dir
        .path()
        .join(format!("{label}.{}", object_file_extension()));
    let exe_path = dir
        .path()
        .join(format!("{label}_cl{}", std::env::consts::EXE_SUFFIX));
    build_executable(&hir.module, &obj_path, &exe_path).expect("build_executable");
    assert!(obj_path.exists(), "expected object file to exist");
    assert!(exe_path.exists(), "expected native executable to exist");

    let aot_exec = Command::new(&exe_path)
        .output()
        .expect("run Cranelift AOT executable");
    assert!(
        aot_exec.status.success(),
        "{label}: AOT exe failed: stderr={}",
        String::from_utf8_lossy(&aot_exec.stderr)
    );
    let aot_combined = normalize_newlines(&String::from_utf8_lossy(&aot_exec.stdout));

    // (c) Rust transpiler backend
    let rust_generated = generate_rust(&hir.module).expect("generate_rust");
    let rust_main = if expected_ret.is_some() {
        "    let ret = __blodus_program::main();\n    println!(\"{}\", ret);"
    } else {
        "    __blodus_program::main();"
    };
    let rust_wrapped = format!(
        "#[allow(dead_code)]\nmod __blodus_program {{\n{rust_generated}\n}}\n\nfn main() {{\n{rust_main}\n}}\n"
    );
    let rust_exe = dir
        .path()
        .join(format!("{label}_rs{}", std::env::consts::EXE_SUFFIX));
    compile_rust_source(&rust_wrapped, &rust_exe, CrateType::Bin)
        .unwrap_or_else(|e| panic!("{label}: compile_rust_source failed:\n{e}\n{rust_wrapped}"));
    let rust_exec = Command::new(&rust_exe)
        .output()
        .expect("run Rust backend executable");
    assert!(
        rust_exec.status.success(),
        "{label}: Rust exe failed: stderr={}",
        String::from_utf8_lossy(&rust_exec.stderr)
    );
    let rust_combined = normalize_newlines(&String::from_utf8_lossy(&rust_exec.stdout));

    // (d) Exact equivalence across all three paths
    assert_eq!(
        jit_combined, aot_combined,
        "{label}: JIT vs AOT output mismatch"
    );
    assert_eq!(
        jit_combined, rust_combined,
        "{label}: JIT vs Rust output mismatch"
    );
}

#[test]
fn hello_verified_matches_across_jit_aot_and_rust() {
    let bld_path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .join("examples")
        .join("hello_verified.bld");
    let src = fs::read_to_string(&bld_path).expect("read hello_verified.bld");
    let parsed = parse(bld_path.to_str().expect("utf-8 path"), &src);
    assert!(parsed.is_ok(), "parse errors: {:?}", parsed.diagnostics);
    let hir = lower_and_check(&parsed.program);
    assert!(hir.is_ok(), "hir errors: {:?}", hir.diagnostics);

    // (a) Cranelift JIT
    let jit_out = run_main_jit(&hir.module)
        .expect("run_main_jit")
        .expect("expected return value")
        .to_string();
    assert_eq!(jit_out, "42");

    // (b) Cranelift AOT object + native link
    let dir = TempDirGuard::new("hello_verified");
    let obj_path = dir
        .path()
        .join(format!("hello_verified.{}", object_file_extension()));
    let exe_path = dir
        .path()
        .join(format!("hello_verified_cl{}", std::env::consts::EXE_SUFFIX));
    build_executable(&hir.module, &obj_path, &exe_path).expect("build_executable");
    assert!(obj_path.exists(), "expected object file to exist");
    assert!(exe_path.exists(), "expected native executable to exist");

    let aot_exec = Command::new(&exe_path)
        .output()
        .expect("run Cranelift AOT executable");
    assert!(
        aot_exec.status.success(),
        "AOT exe failed: stderr={}",
        String::from_utf8_lossy(&aot_exec.stderr)
    );
    let aot_out = String::from_utf8_lossy(&aot_exec.stdout).trim().to_string();
    assert_eq!(aot_out, "42");

    // (c) Rust transpiler backend
    let rust_generated = generate_rust(&hir.module).expect("generate_rust");
    let rust_wrapped = format!(
        "#[allow(dead_code)]\nmod __blodus_program {{\n{rust_generated}\n}}\n\nfn main() {{\n    println!(\"{{:?}}\", __blodus_program::main());\n}}\n"
    );
    let rust_exe = dir
        .path()
        .join(format!("hello_verified_rs{}", std::env::consts::EXE_SUFFIX));
    compile_rust_source(&rust_wrapped, &rust_exe, CrateType::Bin).expect("compile_rust_source");
    let rust_exec = Command::new(&rust_exe)
        .output()
        .expect("run Rust backend executable");
    assert!(
        rust_exec.status.success(),
        "Rust exe failed: stderr={}",
        String::from_utf8_lossy(&rust_exec.stderr)
    );
    let rust_out = String::from_utf8_lossy(&rust_exec.stdout)
        .trim()
        .to_string();
    assert_eq!(rust_out, "42");

    // (d) Exact equivalence across all three paths
    assert_eq!(jit_out, aot_out);
    assert_eq!(jit_out, rust_out);
}

#[test]
fn loops_while_and_for_match_across_jit_aot_and_rust() {
    let src = r#"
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

fn main() -> i64 uses(none) {
    let a = sum_while(7);
    let b = sum_while(0);
    let c = sum_for(2, 6);
    let d = sum_for(5, 5);
    let e = sum_for(9, 3);
    return a + b + c + d + e;
}
"#;
    // a = 21, b = 0, c = 14, d = 0, e = 0 -> 35
    assert_program_equivalence("loops_equiv", src, Some(JitValue::Int(35)), "");
}

#[test]
fn arrays_slices_and_len_match_across_jit_aot_and_rust() {
    let src = r#"
fn sum_slice(arr: read [i64]) -> i64 uses(none) {
    let mut acc: i64 = 0;
    for i in 0..len(arr) {
        acc += arr[i];
    }
    return acc;
}

fn add_at(arr: write [i64], idx: i64, delta: i64) uses(none) {
    arr[idx] += delta;
}

fn main() -> i64 uses(none) {
    let mut xs = [10, 20, 30, 40];
    xs[1] = 25;
    add_at(xs, 3, 5);
    let total = sum_slice(xs);
    let inline_total = sum_slice([1, 2, 3]);
    return total + inline_total + len(xs);
}
"#;
    // xs = [10, 25, 30, 45] -> total = 110, inline_total = 6, len(xs) = 4 -> 120
    assert_program_equivalence("arrays_equiv", src, Some(JitValue::Int(120)), "");
}

#[test]
fn strings_and_screen_io_match_across_jit_aot_and_rust() {
    let unit_src = r#"
fn show_tag(tag: str, v: i64) uses(io) {
    print_str(tag);
    print_str("=");
    println_int(v);
}

fn main() uses(io) {
    let greeting: str = "Hola Blodus";
    println(greeting);
    println();
    show_tag("n", -42);
    print_int(7);
    print_str(" | ");
    println("ñáéíóú");
}
"#;
    assert_program_equivalence(
        "io_unit_equiv",
        unit_src,
        None,
        "Hola Blodus\n\nn=-42\n7 | ñáéíóú\n",
    );

    let ret_src = r#"
fn main() -> i64 uses(io) {
    let items = [3, 5, 8];
    print_str("len=");
    println_int(len(items));
    println();
    let mut sum: i64 = 0;
    for i in 0..len(items) {
        sum += items[i];
    }
    print_int(sum);
    print_str("\n");
    return sum;
}
"#;
    assert_program_equivalence(
        "io_ret_equiv",
        ret_src,
        Some(JitValue::Int(16)),
        "len=3\n\n16\n",
    );
}

#[test]
fn structs_nested_mutation_and_sret_match_across_jit_aot_and_rust() {
    let src = r#"
struct Vec2 {
    x: i64,
    y: i64,
}

struct Body {
    pos: Vec2,
    tag: str,
    active: bool,
}

fn translate(b: write Body, dx: i64, dy: i64) uses(none) {
    b.pos.x += dx;
    b.pos.y += dy;
}

fn clone_scaled(b: Body, factor: i64) -> Body uses(none) {
    return Body {
        pos: Vec2 { x: b.pos.x * factor, y: b.pos.y * factor },
        tag: b.tag,
        active: b.active,
    };
}

fn main() -> i64 uses(io) {
    let mut b1 = Body {
        pos: Vec2 { x: 3, y: 4 },
        tag: "ship",
        active: true,
    };
    let b2 = b1;
    translate(b1, 7, -1);
    let b3 = clone_scaled(b2, 10);
    println(b3.tag);
    print_str("b1=");
    println_int(b1.pos.x + b1.pos.y);
    print_str("b3=");
    println_int(b3.pos.x + b3.pos.y);
    return b1.pos.x + b2.pos.y + b3.pos.x;
}
"#;
    // b1.pos = (10, 3) -> 13; b2.pos = (3, 4); b3.pos = (30, 40) -> 70
    // return = 10 + 4 + 30 = 44
    assert_program_equivalence(
        "structs_equiv",
        src,
        Some(JitValue::Int(44)),
        "ship\nb1=13\nb3=70\n",
    );
}

#[test]
fn enums_payloads_equality_and_exhaustive_match_across_jit_aot_and_rust() {
    let src = r#"
enum State {
    Idle,
    Running,
}

struct Stats {
    hits: i64,
    misses: i64,
}

enum Msg {
    Reset,
    Score(i64),
    Delta(i64, i64),
    Report(Stats),
}

fn step(state: State, msg: Msg) -> Msg uses(io) {
    if state == State::Idle {
        println("idle");
    }
    return match msg {
        Msg::Reset => Msg::Score(0),
        Msg::Score(s) => Msg::Score(s + 10),
        Msg::Delta(a, b) => Msg::Report(Stats { hits: a, misses: b }),
        Msg::Report(st) => Msg::Score(st.hits * 3 - st.misses),
    };
}

fn log_msg(m: Msg) uses(io) {
    match m {
        Msg::Reset => println("reset"),
        Msg::Score(s) => {
            print_str("score=");
            println_int(s);
        }
        Msg::Delta(a, b) => println_int(a + b),
        Msg::Report(st) => println_int(st.hits - st.misses),
    }
}

fn main() -> i64 uses(io) {
    let m1 = step(State::Idle, Msg::Delta(8, 2));
    log_msg(m1);
    let m2 = step(State::Running, m1);
    log_msg(m2);
    let m3 = step(State::Running, m2);
    log_msg(m3);
    return match m3 {
        Msg::Reset => 0,
        Msg::Score(v) => v,
        Msg::Delta(a, b) => a + b,
        Msg::Report(st) => st.hits,
    };
}
"#;
    // m1 = Report(8, 2) -> log "6"
    // m2 = Score(8*3 - 2 = 22) -> log "score=22"
    // m3 = Score(32) -> log "score=32"
    // return 32
    assert_program_equivalence(
        "enums_match_equiv",
        src,
        Some(JitValue::Int(32)),
        "idle\n6\nscore=22\nscore=32\n",
    );
}

#[test]
fn hot_module_struct_enum_and_diverging_match_across_jit_aot_and_rust() {
    let src = r#"
hot_module geom {
    struct Rect {
        w: i64,
        h: i64,
    }

    enum Shape {
        Empty,
        Square(i64),
        Box(Rect),
    }

    fn area(s: Shape) -> i64 uses(none) {
        let bonus = match s {
            Shape::Empty => { return 0; }
            Shape::Square(side) => side * side,
            Shape::Box(r) => r.w * r.h,
        };
        return bonus + 1;
    }
}

fn main() -> i64 uses(io) {
    let a = geom::area(geom::Shape::Empty);
    let b = geom::area(geom::Shape::Square(5));
    let c = geom::area(geom::Shape::Box(geom::Rect { w: 3, h: 4 }));
    println_int(a + b + c);
    return a + b + c;
}
"#;
    // a = 0, b = 26, c = 13 -> 39
    assert_program_equivalence("hot_module_agg_equiv", src, Some(JitValue::Int(39)), "39\n");
}

#[test]
fn arena_sret_str_slice_struct_enum_and_early_return_across_jit_aot_and_rust() {
    let src = r#"
struct Summary {
    title: str,
    values: [i64],
}

enum Reply {
    None,
    Text(str),
    Items([i64]),
    Full(Summary),
}

fn build_text(a: Arena, left: str, right: str) -> str uses(alloc) {
    let c = arena_clone_str(a, left);
    return arena_concat_str(a, c, right);
}

fn build_seq(a: Arena, n: i64, base: i64) -> [i64] uses(alloc) {
    let mut xs = arena_alloc_array(a, n, base);
    for i in 0..n {
        xs[i] = base + i * 3;
    }
    return xs;
}

fn build_summary(outer: Arena, early: bool, name: str) -> Summary uses(alloc) {
    arena tmp(16) {
        let scratch_s = arena_concat_str(tmp, "scratch:", name);
        let scratch_a = arena_alloc_array(tmp, 10, 2);
        if early && len(scratch_s) > 0 && scratch_a[9] == 2 {
            let t = arena_concat_str(outer, name, "-fast");
            let v = build_seq(outer, 5, 10);
            return Summary { title: t, values: v };
        }
    }
    let t2 = build_text(outer, name, "-full");
    let v2 = build_seq(outer, 4, 1);
    return Summary { title: t2, values: v2 };
}

fn make_reply(a: Arena, kind: i64) -> Reply uses(alloc) {
    return match kind {
        0 => Reply::None,
        1 => Reply::Text(arena_concat_str(a, "hi-", "blodus")),
        2 => Reply::Items(build_seq(a, 3, 7)),
        _ => Reply::Full(build_summary(a, true, "node")),
    };
}

fn sum_slice(xs: read [i64]) -> i64 uses(none) {
    let mut acc: i64 = 0;
    for i in 0..len(xs) {
        acc += xs[i];
    }
    return acc;
}

fn main() -> i64 uses(io, alloc) {
    let mut total: i64 = 0;
    arena a {
        let s1 = build_summary(a, false, "job");
        println(s1.title);
        total += sum_slice(s1.values);

        for k in 0..4 {
            let r = make_reply(a, k);
            match r {
                Reply::None => println("none"),
                Reply::Text(msg) => println(msg),
                Reply::Items(xs) => {
                    let s = sum_slice(xs);
                    println_int(s);
                    total += s;
                }
                Reply::Full(sum) => {
                    println(sum.title);
                    let s = sum_slice(sum.values);
                    println_int(s);
                    total += s;
                }
            }
        }
    }
    arena small(8) {
        // Grow past 8 bytes across multiple chunks.
        let big = arena_alloc_array(small, 32, 3);
        let msg = arena_concat_str(small, "grow:", "ok");
        println(msg);
        total += sum_slice(big);
    }
    return total;
}
"#;
    // s1.values: [1, 4, 7, 10] -> 22
    // k=2 Items: [7, 10, 13] -> 30
    // k=3 Full: [10, 13, 16, 19, 22] -> 80
    // small big: 32 * 3 = 96
    // total = 22 + 30 + 80 + 96 = 228
    assert_program_equivalence(
        "arena_sret_equiv",
        src,
        Some(JitValue::Int(228)),
        "job-full\nnone\nhi-blodus\n30\nnode-fast\n80\ngrow:ok\n",
    );
}

#[test]
fn option_result_payloads_and_match_across_jit_aot_and_rust() {
    let src = r#"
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
        return Some("blodus");
    }
    return None;
}

fn opt_slice(give: bool, xs: read [i64]) -> Option<[i64]> uses(none) {
    if give {
        return Some(xs);
    }
    return None;
}

fn res_struct(ok: bool) -> Result<Item, Status> uses(none) {
    if ok {
        return Result::Ok(Item { id: 19, label: "ok-item" });
    }
    return Result::Err(Status::Active(503));
}

fn res_enum(ok: bool) -> Result<Status, str> uses(none) {
    if ok {
        return Ok(Status::Idle);
    }
    return Err("unavailable");
}

fn main() -> i64 uses(io) {
    let mut score: i64 = 0;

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

    match opt_bool(true) {
        Option::Some(b) => {
            if b { score += 1; }
        }
        Option::None => {}
    }

    match opt_str(true) {
        Some(s) => {
            println(s);
            score += str_len(s);
        }
        None => {}
    }

    let xs = [4, 5, 6];
    score += match opt_slice(true, xs) {
        Some(arr) => arr[0] + arr[2],
        None => 0,
    };

    let r_ok = res_struct(true);
    match r_ok {
        Result::Ok(it) => {
            println(it.label);
            score += it.id;
        }
        Result::Err(_) => {}
    }

    score += match res_struct(false) {
        Ok(it) => it.id,
        Err(st) => match st {
            Status::Idle => 0,
            Status::Active(code) => code,
        },
    };

    let r_err = res_enum(false);
    match r_err {
        Ok(_) => {}
        Err(msg) => {
            println(msg);
            score += str_len(msg);
        }
    }

    return score;
}
"#;
    // 12 + 3 + 1 + 6 + 10 + 19 + 503 + 11 = 565
    assert_program_equivalence(
        "opt_res_match_equiv",
        src,
        Some(JitValue::Int(565)),
        "err\nblodus\nok-item\nunavailable\n",
    );
}

#[test]
fn try_operator_and_arena_cleanup_across_jit_aot_and_rust() {
    let src = r#"
struct BigPayload {
    x: i64,
    y: i64,
    z: i64,
}

fn find_opt(ok: bool) -> Option<i64> uses(none) {
    if ok {
        return Some(21);
    }
    return None;
}

fn combine_opts(a: bool, b: bool) -> Option<i64> uses(none) {
    let x = find_opt(a)?;
    let y = find_opt(b)?;
    return Some(x + y);
}

fn slice_res(ok: bool, xs: read [i64]) -> Result<[i64], i64> uses(none) {
    if ok {
        return Ok(xs);
    }
    return Err(-77);
}

fn big_res(ok: bool) -> Result<BigPayload, i64> uses(none) {
    if ok {
        return Ok(BigPayload { x: 10, y: 20, z: 30 });
    }
    return Err(-88);
}

fn check_differing_payloads(use_slice: bool, use_big: bool, xs: read [i64]) -> Result<i32, i64> uses(alloc) {
    arena a(64) {
        let scratch = arena_alloc_array(a, 4, 7);
        let s = slice_res(use_slice, xs)?;
        let b = big_res(use_big)?;
        let sum: i64 = s[0] + s[1] + b.x + b.y + b.z + scratch[0];
        if sum == 77 {
            return Ok(100);
        }
    }
    return Ok(1);
}

fn main() -> i64 uses(io, alloc) {
    let mut total: i64 = 0;

    total += match combine_opts(true, true) {
        Some(v) => v,
        None => 0,
    };
    total += match combine_opts(true, false) {
        Some(v) => v,
        None => 5,
    };

    let xs = [4, 6];
    let r1 = check_differing_payloads(true, true, xs);
    match r1 {
        Ok(v) => {
            println_int(v);
            total += 1000;
        }
        Err(e) => {
            total += e;
        }
    }
    total += match check_differing_payloads(false, true, xs) {
        Ok(_) => 0,
        Err(e) => e,
    };
    total += match check_differing_payloads(true, false, xs) {
        Ok(_) => 0,
        Err(e) => e,
    };

    return total;
}
"#;
    // 42 + 5 + 1000 + (-77) + (-88) = 882
    assert_program_equivalence("try_arena_equiv", src, Some(JitValue::Int(882)), "100\n");
}

#[test]
fn string_builtins_match_across_jit_aot_and_rust() {
    let src = r#"
fn main() -> i64 uses(io, alloc) {
    let mut score: i64 = 0;
    if str_len("") == 0 && str_len("blodus") == 6 && str_len("ñ") == 2 {
        score += 10;
    }
    if str_eq("abc", "abc") && !str_eq("abc", "abd") && !str_eq("ab", "abc") {
        score += 20;
    }
    if str_starts_with("blodus-v0.3", "blodus")
        && str_starts_with("blodus", "")
        && !str_starts_with("hi", "hello")
    {
        score += 30;
    }
    arena a {
        let joined = arena_concat_str(a, "std/", "arena");
        let cloned = arena_clone_str(a, "std/arena");
        println(joined);
        if str_len(joined) == 9 && str_eq(joined, cloned) && str_starts_with(joined, "std/") {
            score += 40;
        }
    }
    return score;
}
"#;
    assert_program_equivalence(
        "string_builtins_equiv",
        src,
        Some(JitValue::Int(100)),
        "std/arena\n",
    );
}
