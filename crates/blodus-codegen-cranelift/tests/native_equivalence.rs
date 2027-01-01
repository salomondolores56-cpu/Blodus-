use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use blodus_codegen_cranelift::{build_executable, object_file_extension, run_main_jit};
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
