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

#[test]
fn std_string_and_arena_resolve_and_slice_from_external_temp_working_dir() {
    let dir = TempDirGuard::new("ext_std_v2");
    let prog = dir.path().join("prog_v2.bld");
    fs::write(
        &prog,
        r#"
import std/string;
import std/arena;
import std/io;

fn helper_target(flag: bool) -> i64 uses(io, alloc) {
    arena a {
        let joined = arena::join_two(a, "blo", "-", "dus");
        let cloned = arena::clone_str(a, joined);
        let zeros = arena::alloc_zeroed(a, 3);
        let mut bonus: i64 = 0;
        if flag && string::starts_with(cloned, "blo-") && string::eq(joined, cloned) && !string::is_empty(cloned) {
            bonus = 10;
        }
        let combined = string::concat_in_arena(a, cloned, "!");
        io::write_line(combined);
        return len(zeros) + bonus;
    }
}

fn main() -> i64 uses(io, alloc) {
    return helper_target(true);
}
"#,
    )
    .expect("write prog_v2.bld");

    for backend in ["rust", "cranelift"] {
        let output = Command::new(env!("CARGO_BIN_EXE_blodusc"))
            .current_dir(dir.path())
            .args(["run", "prog_v2.bld", &format!("--backend={backend}")])
            .output()
            .expect("run blodusc from external temp cwd");

        assert!(
            output.status.success(),
            "backend={backend} stderr: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let stdout = String::from_utf8(output.stdout)
            .expect("utf-8 stdout")
            .replace("\r\n", "\n");
        assert_eq!(stdout, "blo-dus!\n13\n", "backend={backend}");
    }

    let slice_out = Command::new(env!("CARGO_BIN_EXE_blodusc"))
        .current_dir(dir.path())
        .args(["slice", "prog_v2.bld", "helper_target"])
        .output()
        .expect("run blodusc slice from external temp cwd");

    assert!(
        slice_out.status.success(),
        "slice stderr: {}",
        String::from_utf8_lossy(&slice_out.stderr)
    );
    let slice_text = String::from_utf8(slice_out.stdout).expect("utf-8 slice stdout");
    assert!(slice_text.contains("fn helper_target("), "{slice_text}");
    assert!(slice_text.contains("fn join_two("), "{slice_text}");
    assert!(slice_text.contains("fn starts_with("), "{slice_text}");
    assert!(slice_text.contains("tokens estimados:"), "{slice_text}");
}
