use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Self {
        let seq = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "blodus_examples_e2e_{label}_{}_{}",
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

fn blodusc_bin() -> &'static str {
    env!("CARGO_BIN_EXE_blodusc")
}

fn examples_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .join("examples")
}

fn extract_json_usize(json: &str, key: &str) -> Option<usize> {
    let needle = format!("\"{key}\":");
    let start = json.find(&needle)? + needle.len();
    let rest = json[start..].trim_start();
    let end = rest
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(rest.len());
    if end == 0 {
        return None;
    }
    rest[..end].parse::<usize>().ok()
}

fn estimate_tokens(text: &str) -> usize {
    text.chars().count().div_ceil(4)
}

#[test]
fn hello_verified_check_build_and_run() {
    let dir = TempDirGuard::new("hello");
    let bld = examples_dir().join("hello_verified.bld");
    let exe = dir
        .path()
        .join(format!("hello_verified{}", std::env::consts::EXE_SUFFIX));

    // 1. check
    let check_out = Command::new(blodusc_bin())
        .args([
            "check",
            bld.to_str().expect("utf-8 bld path"),
            "--format=json",
        ])
        .output()
        .expect("run blodusc check");
    assert!(
        check_out.status.success(),
        "check failed: stderr={}",
        String::from_utf8_lossy(&check_out.stderr)
    );
    let check_json = String::from_utf8_lossy(&check_out.stdout);
    assert!(
        check_json.contains("\"status\":\"ok\""),
        "check json: {check_json}"
    );
    assert!(
        check_json.contains("\"verified\":2"),
        "check json: {check_json}"
    );

    // 2. build (verification + rustc)
    let build_start = Instant::now();
    let build_out = Command::new(blodusc_bin())
        .args([
            "build",
            bld.to_str().expect("utf-8 bld path"),
            "-o",
            exe.to_str().expect("utf-8 exe path"),
            "--format=json",
        ])
        .output()
        .expect("run blodusc build");
    let build_elapsed_ms = build_start.elapsed().as_secs_f64() * 1000.0;
    assert!(
        build_out.status.success(),
        "build failed: stderr={}",
        String::from_utf8_lossy(&build_out.stderr)
    );
    assert!(exe.exists(), "expected built binary at {}", exe.display());

    let exe_out = Command::new(&exe)
        .output()
        .expect("execute built hello_verified binary");
    assert!(
        exe_out.status.success(),
        "binary failed: stderr={}",
        String::from_utf8_lossy(&exe_out.stderr)
    );
    let exe_stdout = String::from_utf8_lossy(&exe_out.stdout);
    assert_eq!(exe_stdout.trim(), "42", "unexpected binary stdout");

    // 3. run
    let run_out = Command::new(blodusc_bin())
        .args(["run", bld.to_str().expect("utf-8 bld path")])
        .output()
        .expect("run blodusc run");
    assert!(
        run_out.status.success(),
        "run failed: stderr={}",
        String::from_utf8_lossy(&run_out.stderr)
    );
    let run_stdout = String::from_utf8_lossy(&run_out.stdout);
    assert_eq!(run_stdout.trim(), "42", "unexpected run stdout");

    println!("[BENCH] hello_verified build wall time (verify + rustc): {build_elapsed_ms:.2} ms");
}

#[test]
fn broken_contract_reports_e4001_json_counterexample() {
    let bld = examples_dir().join("broken_contract.bld");

    let out = Command::new(blodusc_bin())
        .args([
            "verify",
            bld.to_str().expect("utf-8 bld path"),
            "--format=json",
        ])
        .output()
        .expect("run blodusc verify on broken_contract.bld");

    assert_eq!(
        out.status.code(),
        Some(1),
        "expected exit code 1, stdout={}, stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stdout.contains("\"status\":\"error\""), "stdout: {stdout}");
    assert!(stdout.contains("\"failed\":1"), "stdout: {stdout}");
    assert!(stderr.contains("\"code\":\"E4001\""), "stderr: {stderr}");
    assert!(stderr.contains("\"counterexample\":{"), "stderr: {stderr}");
    assert!(
        stderr.contains("\"result\":\"Accion::Permitir\""),
        "stderr: {stderr}"
    );
}

#[test]
fn multi_module_slice_reduction_and_smg_cache_bench() {
    let dir = TempDirGuard::new("multi_module");
    let bld = examples_dir().join("multi_module_slice.bld");
    let cache_db = dir.path().join("multi_module.redb");
    let full_src = fs::read_to_string(&bld).expect("read multi_module_slice.bld");
    let full_tokens = estimate_tokens(&full_src);

    // 1. Context slice (text)
    let slice_text_out = Command::new(blodusc_bin())
        .args([
            "slice",
            bld.to_str().expect("utf-8 bld path"),
            "procesar_orden",
            "--format=text",
        ])
        .output()
        .expect("run blodusc slice text");
    assert!(
        slice_text_out.status.success(),
        "slice text failed: stderr={}",
        String::from_utf8_lossy(&slice_text_out.stderr)
    );
    let slice_text = String::from_utf8_lossy(&slice_text_out.stdout);
    assert!(
        slice_text.contains("fn procesar_orden("),
        "missing target fn"
    );
    assert!(
        slice_text.contains("let subtotal = calcular_subtotal("),
        "missing target body"
    );
    assert!(
        slice_text.contains("fn calcular_subtotal("),
        "missing dependency stub calcular_subtotal"
    );
    assert!(
        slice_text.contains("fn calcular_impuesto("),
        "missing dependency stub calcular_impuesto"
    );
    assert!(
        slice_text.contains("fn ejecutar_cierre_orden("),
        "missing caller stub ejecutar_cierre_orden"
    );
    assert!(
        !slice_text.contains("tasa_fija = 1000"),
        "dependency body leaked into slice"
    );
    assert!(
        !slice_text.contains("comision_gestion"),
        "caller body leaked into slice"
    );
    assert!(
        !slice_text.contains("evaluar_riesgo_fraude"),
        "unrelated helper leaked into slice"
    );

    // 2. Context slice (json) for exact token measurement
    let slice_json_out = Command::new(blodusc_bin())
        .args([
            "slice",
            bld.to_str().expect("utf-8 bld path"),
            "procesar_orden",
            "--format=json",
        ])
        .output()
        .expect("run blodusc slice json");
    assert!(
        slice_json_out.status.success(),
        "slice json failed: stderr={}",
        String::from_utf8_lossy(&slice_json_out.stderr)
    );
    let slice_json = String::from_utf8_lossy(&slice_json_out.stdout);
    let slice_tokens = extract_json_usize(&slice_json, "estimated_tokens")
        .expect("missing estimated_tokens in slice JSON");
    assert!(full_tokens > 0);

    let reduction_pct = (1.0 - (slice_tokens as f64 / full_tokens as f64)) * 100.0;
    assert!(
        reduction_pct >= 70.0,
        "expected >= 70% token reduction, got {reduction_pct:.2}% ({slice_tokens} / {full_tokens})"
    );

    // 3. Cold verification with redb cache
    let cache_flag = format!("--cache={}", cache_db.to_string_lossy());
    let cold_start = Instant::now();
    let cold_out = Command::new(blodusc_bin())
        .args([
            "verify",
            bld.to_str().expect("utf-8 bld path"),
            "--format=json",
            &cache_flag,
        ])
        .output()
        .expect("run cold blodusc verify");
    let cold_ms = cold_start.elapsed().as_secs_f64() * 1000.0;
    assert!(
        cold_out.status.success(),
        "cold verify failed: stderr={}",
        String::from_utf8_lossy(&cold_out.stderr)
    );
    let cold_json = String::from_utf8_lossy(&cold_out.stdout);
    let cold_verified = extract_json_usize(&cold_json, "verified").expect("cold verified");
    let cold_cached = extract_json_usize(&cold_json, "cached").expect("cold cached");
    assert!(
        cold_verified >= 12,
        "expected >=12 verified functions, got {cold_verified}"
    );
    assert_eq!(cold_cached, 0, "cold run must not hit cache");
    assert!(cache_db.exists(), "expected redb cache file to be created");

    // 4. Cached verification with redb cache
    let cached_start = Instant::now();
    let cached_out = Command::new(blodusc_bin())
        .args([
            "verify",
            bld.to_str().expect("utf-8 bld path"),
            "--format=json",
            &cache_flag,
        ])
        .output()
        .expect("run cached blodusc verify");
    let cached_ms = cached_start.elapsed().as_secs_f64() * 1000.0;
    assert!(
        cached_out.status.success(),
        "cached verify failed: stderr={}",
        String::from_utf8_lossy(&cached_out.stderr)
    );
    let cached_json = String::from_utf8_lossy(&cached_out.stdout);
    let warm_verified = extract_json_usize(&cached_json, "verified").expect("warm verified");
    let warm_cached = extract_json_usize(&cached_json, "cached").expect("warm cached");
    assert_eq!(warm_verified, 0, "warm run must skip re-verification");
    assert_eq!(
        warm_cached, cold_verified,
        "warm run must serve all nodes from cache"
    );

    let speedup = if cached_ms > 0.0 {
        cold_ms / cached_ms
    } else {
        f64::INFINITY
    };

    println!(
        "[BENCH] multi_module_slice (procesar_orden): slice_tokens={slice_tokens}, full_tokens={full_tokens}, reduction={reduction_pct:.2}%"
    );
    println!(
        "[BENCH] multi_module_slice verify ({cold_verified} nodes): cold={cold_ms:.2} ms, cached={cached_ms:.2} ms, speedup={speedup:.2}x"
    );
}

#[test]
fn hello_verified_cranelift_matches_rust_backend() {
    let dir = TempDirGuard::new("hello_cl");
    let bld = examples_dir().join("hello_verified.bld");
    let exe = dir
        .path()
        .join(format!("hello_cl{}", std::env::consts::EXE_SUFFIX));

    let cl_run = Command::new(blodusc_bin())
        .args([
            "run",
            bld.to_str().expect("utf-8 bld path"),
            "--backend=cranelift",
        ])
        .output()
        .expect("run blodusc --backend=cranelift");
    assert!(
        cl_run.status.success(),
        "cranelift run failed: stderr={}",
        String::from_utf8_lossy(&cl_run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&cl_run.stdout).trim(), "42");

    let rs_run = Command::new(blodusc_bin())
        .args([
            "run",
            bld.to_str().expect("utf-8 bld path"),
            "--backend=rust",
        ])
        .output()
        .expect("run blodusc --backend=rust");
    assert!(
        rs_run.status.success(),
        "rust run failed: stderr={}",
        String::from_utf8_lossy(&rs_run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&rs_run.stdout).trim(), "42");

    let cl_build = Command::new(blodusc_bin())
        .args([
            "build",
            bld.to_str().expect("utf-8 bld path"),
            "--backend=cranelift",
            "-o",
            exe.to_str().expect("utf-8 exe path"),
        ])
        .output()
        .expect("build blodusc --backend=cranelift");
    assert!(
        cl_build.status.success(),
        "cranelift build failed: stderr={}",
        String::from_utf8_lossy(&cl_build.stderr)
    );
    let exe_out = Command::new(&exe)
        .output()
        .expect("execute cranelift binary");
    assert!(
        exe_out.status.success(),
        "cranelift exe failed: stderr={}",
        String::from_utf8_lossy(&exe_out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&exe_out.stdout).trim(), "42");
}

fn std_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .join("std")
}

fn normalize_newlines(s: &str) -> String {
    s.replace("\r\n", "\n")
}

fn bench_backend_pair(file_name: &str, expected_trimmed: &str) {
    let dir = TempDirGuard::new(&format!("bench_{file_name}"));
    let bld = examples_dir().join(file_name);
    let bld_str = bld.to_str().expect("utf-8 bld path");

    // 1. Cranelift JIT (`blodusc run --backend=cranelift`)
    let cl_jit_start = Instant::now();
    let cl_jit = Command::new(blodusc_bin())
        .args(["run", bld_str, "--backend=cranelift"])
        .output()
        .expect("run cranelift jit");
    let cl_jit_ms = cl_jit_start.elapsed().as_secs_f64() * 1000.0;
    assert!(
        cl_jit.status.success(),
        "{file_name} cranelift jit failed: stderr={}",
        String::from_utf8_lossy(&cl_jit.stderr)
    );
    let cl_jit_out = normalize_newlines(&String::from_utf8_lossy(&cl_jit.stdout))
        .trim()
        .to_string();
    assert_eq!(cl_jit_out, expected_trimmed);

    // 2. Cranelift AOT (`blodusc build --backend=cranelift` + native exe)
    let cl_exe = dir
        .path()
        .join(format!("cl_aot{}", std::env::consts::EXE_SUFFIX));
    let cl_aot_build_start = Instant::now();
    let cl_aot_build = Command::new(blodusc_bin())
        .args([
            "build",
            bld_str,
            "--backend=cranelift",
            "-o",
            cl_exe.to_str().expect("utf-8 exe path"),
        ])
        .output()
        .expect("build cranelift aot");
    let cl_aot_build_ms = cl_aot_build_start.elapsed().as_secs_f64() * 1000.0;
    assert!(
        cl_aot_build.status.success(),
        "{file_name} cranelift aot build failed: stderr={}",
        String::from_utf8_lossy(&cl_aot_build.stderr)
    );
    let cl_aot_run_start = Instant::now();
    let cl_aot_run = Command::new(&cl_exe)
        .output()
        .expect("exec cranelift aot exe");
    let cl_aot_run_ms = cl_aot_run_start.elapsed().as_secs_f64() * 1000.0;
    assert!(cl_aot_run.status.success());
    let cl_aot_out = normalize_newlines(&String::from_utf8_lossy(&cl_aot_run.stdout))
        .trim()
        .to_string();
    assert_eq!(cl_aot_out, expected_trimmed);

    // 3. Rust run (`blodusc run --backend=rust`)
    let rs_run_start = Instant::now();
    let rs_run = Command::new(blodusc_bin())
        .args(["run", bld_str, "--backend=rust"])
        .output()
        .expect("run rust backend");
    let rs_run_ms = rs_run_start.elapsed().as_secs_f64() * 1000.0;
    assert!(
        rs_run.status.success(),
        "{file_name} rust run failed: stderr={}",
        String::from_utf8_lossy(&rs_run.stderr)
    );
    let rs_run_out = normalize_newlines(&String::from_utf8_lossy(&rs_run.stdout))
        .trim()
        .to_string();
    assert_eq!(rs_run_out, expected_trimmed);

    // 4. Rust AOT build + run (`blodusc build --backend=rust` + native exe)
    let rs_exe = dir
        .path()
        .join(format!("rs_aot{}", std::env::consts::EXE_SUFFIX));
    let rs_build_start = Instant::now();
    let rs_build = Command::new(blodusc_bin())
        .args([
            "build",
            bld_str,
            "--backend=rust",
            "-o",
            rs_exe.to_str().expect("utf-8 exe path"),
        ])
        .output()
        .expect("build rust backend");
    let rs_build_ms = rs_build_start.elapsed().as_secs_f64() * 1000.0;
    assert!(
        rs_build.status.success(),
        "{file_name} rust build failed: stderr={}",
        String::from_utf8_lossy(&rs_build.stderr)
    );
    let rs_exec_start = Instant::now();
    let rs_exec = Command::new(&rs_exe).output().expect("exec rust exe");
    let rs_exec_ms = rs_exec_start.elapsed().as_secs_f64() * 1000.0;
    assert!(rs_exec.status.success());
    let rs_exec_out = normalize_newlines(&String::from_utf8_lossy(&rs_exec.stdout))
        .trim()
        .to_string();
    assert_eq!(rs_exec_out, expected_trimmed);

    let jit_speedup = rs_run_ms / cl_jit_ms.max(0.001);
    let aot_build_speedup = rs_build_ms / cl_aot_build_ms.max(0.001);
    println!(
        "[BENCH] {file_name} compile+run: cranelift_jit={cl_jit_ms:.2} ms vs rust_run={rs_run_ms:.2} ms (speedup={jit_speedup:.2}x) | cranelift_aot_build={cl_aot_build_ms:.2} ms (exec={cl_aot_run_ms:.2} ms) vs rust_build={rs_build_ms:.2} ms (exec={rs_exec_ms:.2} ms) (aot_build_speedup={aot_build_speedup:.2}x)"
    );
}

#[test]
fn cranelift_vs_rust_compile_and_run_bench() {
    bench_backend_pair("hello_verified.bld", "42");
    bench_backend_pair("verified_loop_sum.bld", "125");
    bench_backend_pair(
        "stdlib_showcase.bld",
        "Blodus v0.2.0 stdlib showcase\nsummary=212\n212",
    );
}

#[test]
fn loop_invariants_smg_cache_verify_bench() {
    for (file_name, expected_nodes) in [
        ("verified_loop_sum.bld", 4usize),
        ("verified_array_search.bld", 5usize),
    ] {
        let dir = TempDirGuard::new(&format!("loop_cache_{file_name}"));
        let bld = examples_dir().join(file_name);
        let cache_db = dir.path().join("verify.redb");
        let cache_flag = format!("--cache={}", cache_db.to_string_lossy());

        let cold_start = Instant::now();
        let cold_out = Command::new(blodusc_bin())
            .args([
                "verify",
                bld.to_str().expect("utf-8 bld path"),
                "--format=json",
                &cache_flag,
            ])
            .output()
            .expect("cold verify");
        let cold_ms = cold_start.elapsed().as_secs_f64() * 1000.0;
        assert!(
            cold_out.status.success(),
            "{file_name} cold verify failed: stderr={}",
            String::from_utf8_lossy(&cold_out.stderr)
        );
        let cold_json = String::from_utf8_lossy(&cold_out.stdout);
        let cold_verified = extract_json_usize(&cold_json, "verified").expect("cold verified");
        let cold_cached = extract_json_usize(&cold_json, "cached").expect("cold cached");
        assert_eq!(cold_verified, expected_nodes);
        assert_eq!(cold_cached, 0);

        let warm_start = Instant::now();
        let warm_out = Command::new(blodusc_bin())
            .args([
                "verify",
                bld.to_str().expect("utf-8 bld path"),
                "--format=json",
                &cache_flag,
            ])
            .output()
            .expect("warm verify");
        let warm_ms = warm_start.elapsed().as_secs_f64() * 1000.0;
        assert!(
            warm_out.status.success(),
            "{file_name} warm verify failed: stderr={}",
            String::from_utf8_lossy(&warm_out.stderr)
        );
        let warm_json = String::from_utf8_lossy(&warm_out.stdout);
        let warm_verified = extract_json_usize(&warm_json, "verified").expect("warm verified");
        let warm_cached = extract_json_usize(&warm_json, "cached").expect("warm cached");
        assert_eq!(warm_verified, 0);
        assert_eq!(warm_cached, expected_nodes);

        let speedup = cold_ms / warm_ms.max(0.001);
        println!(
            "[BENCH] {file_name} verify ({expected_nodes} nodes): cold={cold_ms:.2} ms, cached={warm_ms:.2} ms, speedup={speedup:.2}x"
        );
    }
}

#[test]
fn stdlib_context_slice_bench() {
    let bld = examples_dir().join("stdlib_showcase.bld");
    let full_tokens = estimate_tokens(&fs::read_to_string(&bld).expect("read stdlib_showcase.bld"))
        + estimate_tokens(&fs::read_to_string(std_dir().join("math.bld")).expect("read math.bld"))
        + estimate_tokens(
            &fs::read_to_string(std_dir().join("array.bld")).expect("read array.bld"),
        )
        + estimate_tokens(&fs::read_to_string(std_dir().join("io.bld")).expect("read io.bld"));

    let slice_out = Command::new(blodusc_bin())
        .args([
            "slice",
            bld.to_str().expect("utf-8 bld path"),
            "compute_total",
            "--format=json",
        ])
        .output()
        .expect("run blodusc slice on stdlib_showcase.bld");
    assert!(
        slice_out.status.success(),
        "slice failed: stderr={}",
        String::from_utf8_lossy(&slice_out.stderr)
    );
    let slice_json = String::from_utf8_lossy(&slice_out.stdout);
    let slice_tokens = extract_json_usize(&slice_json, "estimated_tokens")
        .expect("missing estimated_tokens in slice JSON");
    let reduction_pct = (1.0 - (slice_tokens as f64 / full_tokens as f64)) * 100.0;
    assert!(
        reduction_pct >= 70.0,
        "expected >= 70% token reduction with std/, got {reduction_pct:.2}% ({slice_tokens} / {full_tokens})"
    );
    println!(
        "[BENCH] stdlib_showcase slice (compute_total): slice_tokens={slice_tokens}, full_tokens={full_tokens}, reduction={reduction_pct:.2}%"
    );
}
