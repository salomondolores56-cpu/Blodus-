use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("blodus_cli_{label}_{}", std::process::id()));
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
fn std_imports_resolve_from_external_temp_working_dir() {
    let dir = TempDirGuard::new("ext_std");
    let prog = dir.path().join("prog.bld");
    fs::write(
        &prog,
        r#"
import "std/math.bld";
import std::array;
import "std/io.bld";

fn main() -> i64 uses(io) {
    let xs = [2, 4, 6];
    let s = array::sum(xs);
    let c = math::clamp(s, 0, 10);
    io::write_line_int(c);
    return c;
}
"#,
    )
    .expect("write prog.bld");

    let output = Command::new(env!("CARGO_BIN_EXE_blodusc"))
        .current_dir(dir.path())
        .args(["run", "prog.bld", "--backend=cranelift"])
        .output()
        .expect("run blodusc from external temp cwd");

    assert!(
        output.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8(output.stdout)
        .expect("utf-8 stdout")
        .replace("\r\n", "\n");
    assert_eq!(stdout, "10\n10\n");
}
