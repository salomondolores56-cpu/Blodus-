//! Interfaz de línea de comandos del compilador `blodusc`.

use std::io::{self, Write};

use blodus_ast::Diagnostic;
use blodus_hir::{lower_and_check, NodeId};
use blodus_parser::parse;
use blodus_smg::{estimate_tokens, SemanticGraph, SemanticMemoryGraph};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum OutputFormat {
    Text,
    Json,
}

/// Devuelve el banner de versión del compilador.
fn version_banner() -> String {
    format!("blodusc {}", env!("CARGO_PKG_VERSION"))
}

fn write_diagnostics(
    diags: &[Diagnostic],
    format: OutputFormat,
    err: &mut dyn Write,
) -> io::Result<()> {
    for diag in diags {
        match format {
            OutputFormat::Json => writeln!(err, "{}", diag.to_json())?,
            OutputFormat::Text => writeln!(
                err,
                "{}: {} ({}:{}:{})",
                diag.code, diag.message, diag.span.file, diag.span.line, diag.span.col
            )?,
        }
    }
    Ok(())
}

fn write_usage(err: &mut dyn Write) {
    let _ = writeln!(
        err,
        "Uso:\n  blodusc [--version]\n  blodusc slice <archivo.bld> <node_id> [--format=json|--format=text]"
    );
}

fn run_slice(
    file: &str,
    node_id: &str,
    format: OutputFormat,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> i32 {
    let src = match std::fs::read_to_string(file) {
        Ok(content) => content,
        Err(e) => {
            let _ = writeln!(err, "Error al leer '{file}': {e}");
            return 1;
        }
    };

    let parsed = parse(file, &src);
    if !parsed.is_ok() {
        let _ = write_diagnostics(&parsed.diagnostics, format, err);
        return 1;
    }

    let hir = lower_and_check(&parsed.program);
    if !hir.is_ok() {
        let _ = write_diagnostics(&hir.diagnostics, format, err);
        return 1;
    }

    let mut smg = SemanticGraph::in_memory();
    smg.register_source(file, &src);
    let _ = smg.compute_diff(&hir.module);

    let slice = match smg.export_slice(&NodeId::from(node_id)) {
        Ok(s) => s,
        Err(e) => {
            let diag = e.to_diagnostic(file);
            let _ = write_diagnostics(&[diag], format, err);
            return 1;
        }
    };

    match format {
        OutputFormat::Text => {
            let full_tokens = estimate_tokens(&src);
            let pct = if full_tokens > 0 {
                (1.0 - (slice.estimated_tokens as f64 / full_tokens as f64)) * 100.0
            } else {
                0.0
            };
            let _ = write!(out, "{}", slice.render());
            let _ = writeln!(
                out,
                "\n// tokens estimados: {} / archivo completo: {} (reducción {pct:.1}%)",
                slice.estimated_tokens, full_tokens
            );
        }
        OutputFormat::Json => {
            let _ = writeln!(out, "{}", slice.to_json());
        }
    }

    0
}

fn run(args: &[String], out: &mut dyn Write, err: &mut dyn Write) -> i32 {
    if args.is_empty() || (args.len() == 1 && args[0] == "--version") {
        let _ = writeln!(out, "{}", version_banner());
        return 0;
    }

    if args[0] == "slice" {
        if args.len() < 3 || args.len() > 4 {
            write_usage(err);
            return 2;
        }
        let mut format = OutputFormat::Text;
        if let Some(flag) = args.get(3) {
            match flag.as_str() {
                "--format=json" => format = OutputFormat::Json,
                "--format=text" => format = OutputFormat::Text,
                _ => {
                    write_usage(err);
                    return 2;
                }
            }
        }
        return run_slice(&args[1], &args[2], format, out, err);
    }

    write_usage(err);
    2
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut stdout = io::stdout();
    let mut stderr = io::stderr();
    let code = run(&args, &mut stdout, &mut stderr);
    std::process::exit(code);
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::PathBuf;

    use super::{run, version_banner};

    fn temp_bld_path(label: &str) -> PathBuf {
        std::env::temp_dir().join(format!("blodus_cli_{}_{}.bld", std::process::id(), label))
    }

    fn sample_source() -> &'static str {
        r#"
fn dep(x: i32) -> i32 uses(none) requires x > 0 {
    let marcador_dep = 9999;
    return x + marcador_dep;
}

fn objetivo(x: i32) -> i32 uses(none) requires x > 0 {
    let marcador_objetivo = dep(x);
    return marcador_objetivo;
}
"#
    }

    #[test]
    fn formats_version_banner() {
        assert_eq!(version_banner(), "blodusc 0.1.0");
    }

    #[test]
    fn slice_text_outputs_target_body_and_dependency_stub_only() {
        let path = temp_bld_path("text");
        fs::write(&path, sample_source()).unwrap();

        let args = vec![
            "slice".to_string(),
            path.to_string_lossy().into_owned(),
            "objetivo".to_string(),
        ];
        let mut out = Vec::new();
        let mut err = Vec::new();
        let code = run(&args, &mut out, &mut err);
        let _ = fs::remove_file(&path);

        assert_eq!(code, 0, "stderr: {}", String::from_utf8_lossy(&err));
        let text = String::from_utf8(out).unwrap();
        assert!(text.contains("marcador_objetivo"));
        assert!(text.contains("fn dep("));
        assert!(!text.contains("marcador_dep"));
        assert!(text.contains("tokens estimados:"));
    }

    #[test]
    fn slice_json_outputs_structured_object() {
        let path = temp_bld_path("json");
        fs::write(&path, sample_source()).unwrap();

        let args = vec![
            "slice".to_string(),
            path.to_string_lossy().into_owned(),
            "objetivo".to_string(),
            "--format=json".to_string(),
        ];
        let mut out = Vec::new();
        let mut err = Vec::new();
        let code = run(&args, &mut out, &mut err);
        let _ = fs::remove_file(&path);

        assert_eq!(code, 0, "stderr: {}", String::from_utf8_lossy(&err));
        let json = String::from_utf8(out).unwrap();
        assert!(json.starts_with("{\"target_node_id\":"), "json: {json}");
    }

    #[test]
    fn slice_unknown_node_returns_1_with_e5001() {
        let path = temp_bld_path("missing");
        fs::write(&path, sample_source()).unwrap();

        let args = vec![
            "slice".to_string(),
            path.to_string_lossy().into_owned(),
            "inexistente".to_string(),
            "--format=json".to_string(),
        ];
        let mut out = Vec::new();
        let mut err = Vec::new();
        let code = run(&args, &mut out, &mut err);
        let _ = fs::remove_file(&path);

        assert_eq!(code, 1);
        let stderr = String::from_utf8(err).unwrap();
        assert!(stderr.contains("E5001"), "stderr: {stderr}");
    }

    #[test]
    fn bad_usage_returns_2() {
        let args = vec!["desconocido".to_string()];
        let mut out = Vec::new();
        let mut err = Vec::new();
        let code = run(&args, &mut out, &mut err);
        assert_eq!(code, 2);
    }
}
