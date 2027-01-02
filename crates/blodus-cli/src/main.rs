//! Interfaz de línea de comandos del compilador `blodusc`.

use std::collections::HashSet;
use std::fmt::Write as _;
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use blodus_ast::{
    write_json_string, Diagnostic, DiagnosticPhase, ImportDecl, ImportTarget, Item, Program, Span,
};
use blodus_codegen_cranelift::{
    build_executable, emit_object, object_file_extension, run_main_jit_with_stdout, ObjectKind,
};
use blodus_codegen_rust::{
    compile_rust_source, generate_rust, generate_rust_with_options, CodegenError, CodegenOptions,
    CrateType,
};
use blodus_hir::{lower_and_check, HirModule, HirNodeKind, NodeId};
use blodus_parser::parse;
use blodus_smg::{estimate_tokens, SemanticGraph, SemanticMemoryGraph};
use blodus_verifier::{NodeStatus, Verifier, VerifyReport};

static RUN_TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum OutputFormat {
    Text,
    Json,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CodegenBackend {
    Rust,
    Cranelift,
}

impl CodegenBackend {
    fn as_str(self) -> &'static str {
        match self {
            Self::Rust => "rust",
            Self::Cranelift => "cranelift",
        }
    }
}

fn parse_backend(value: &str) -> Option<CodegenBackend> {
    match value {
        "rust" => Some(CodegenBackend::Rust),
        "cranelift" => Some(CodegenBackend::Cranelift),
        _ => None,
    }
}

struct TempExeGuard(PathBuf);

impl Drop for TempExeGuard {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

/// Devuelve el banner de versión del compilador.
fn version_banner() -> String {
    format!("blodusc {}", env!("CARGO_PKG_VERSION"))
}

fn json_str(value: &str) -> String {
    let mut buf = String::new();
    write_json_string(value, &mut buf);
    buf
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
        "Uso:\n  blodusc [--version]\n  blodusc check <archivo.bld> [--format=json|--format=text] [--cache=<ruta.redb>]\n  blodusc build <archivo.bld> [-o <salida>|--out=<salida>] [--crate-type=bin|lib] [--backend=rust|cranelift] [--emit-rs=<ruta.rs>] [--format=json|--format=text] [--cache=<ruta.redb>]\n  blodusc run <archivo.bld> [--backend=rust|cranelift] [--format=json|--format=text] [--cache=<ruta.redb>]\n  blodusc verify <archivo.bld> [--format=json|--format=text] [--cache=<ruta.redb>]\n  blodusc slice <archivo.bld> <node_id> [--format=json|--format=text]"
    );
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum ModuleKey {
    Disk(PathBuf),
    EmbeddedStd(String),
}

enum ResolvedImport {
    Disk {
        canonical: PathBuf,
        display_path: String,
        source: String,
    },
    Embedded {
        std_rel: String,
        display_path: String,
        source: &'static str,
    },
}

fn embedded_std_source(std_rel: &str) -> Option<&'static str> {
    match std_rel {
        "std/math.bld" => Some(include_str!("../../../std/math.bld")),
        "std/array.bld" => Some(include_str!("../../../std/array.bld")),
        "std/io.bld" => Some(include_str!("../../../std/io.bld")),
        "std/string.bld" => Some(include_str!("../../../std/string.bld")),
        "std/arena.bld" => Some(include_str!("../../../std/arena.bld")),
        _ => None,
    }
}

fn is_std_import(imp: &ImportDecl, norm_rel: &str) -> bool {
    if norm_rel.starts_with("std/") {
        return true;
    }
    matches!(&imp.target, ImportTarget::Module(segs) if segs.first().map(String::as_str) == Some("std"))
}

fn abs_path_best_effort(path: &Path) -> PathBuf {
    if path.is_absolute() {
        path.to_path_buf()
    } else if let Ok(cwd) = std::env::current_dir() {
        cwd.join(path)
    } else {
        path.to_path_buf()
    }
}

fn push_ancestor_candidates(out: &mut Vec<PathBuf>, start: &Path, rel: &str) {
    for anc in start.ancestors() {
        if anc.as_os_str().is_empty() {
            continue;
        }
        out.push(anc.join(rel));
    }
}

fn resolve_import(
    imp: &ImportDecl,
    importing_file: &Path,
    input_root_file: &Path,
) -> Result<ResolvedImport, Box<Diagnostic>> {
    let raw_rel = imp.to_file_path();
    let norm_rel = raw_rel.replace('\\', "/");

    if is_std_import(imp, &norm_rel) {
        let mut candidates: Vec<PathBuf> = Vec::new();

        // 1. Ancestros del archivo `.bld` de entrada (y del archivo que importa).
        let abs_root = abs_path_best_effort(input_root_file);
        if let Some(root_dir) = abs_root.parent() {
            push_ancestor_candidates(&mut candidates, root_dir, &norm_rel);
        }
        let abs_importing = abs_path_best_effort(importing_file);
        if let Some(imp_dir) = abs_importing.parent() {
            push_ancestor_candidates(&mut candidates, imp_dir, &norm_rel);
        }

        // 2. Variable de entorno `BLODUS_STD_DIR`.
        if let Some(std_dir) = std::env::var_os("BLODUS_STD_DIR") {
            let dir_path = PathBuf::from(std_dir);
            if let Some(stripped) = norm_rel.strip_prefix("std/") {
                candidates.push(dir_path.join(stripped));
            }
            candidates.push(dir_path.join(&norm_rel));
        }

        // 3. Ancestros del directorio de trabajo actual.
        if let Ok(cwd) = std::env::current_dir() {
            push_ancestor_candidates(&mut candidates, &cwd, &norm_rel);
        }

        // 4. Ancestros del ejecutable actual.
        if let Ok(exe) = std::env::current_exe() {
            if let Some(exe_dir) = exe.parent() {
                push_ancestor_candidates(&mut candidates, exe_dir, &norm_rel);
            }
        }

        // 5. Raíz del workspace en tiempo de compilación (`CARGO_MANIFEST_DIR/../..`).
        candidates.push(
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("..")
                .join("..")
                .join(&norm_rel),
        );

        for cand in candidates {
            if cand.is_file() {
                let canonical = fs::canonicalize(&cand).unwrap_or_else(|_| cand.clone());
                let source = fs::read_to_string(&canonical).map_err(|e| {
                    Box::new(Diagnostic::error(
                        DiagnosticPhase::Parser,
                        "E2002",
                        imp.span.clone(),
                        format!("Error al leer el módulo estándar '{}': {e}", cand.display()),
                    ))
                })?;
                return Ok(ResolvedImport::Disk {
                    canonical,
                    display_path: cand.to_string_lossy().into_owned(),
                    source,
                });
            }
        }

        // Respaldo embebido para `std/{math,array,io}.bld`.
        if let Some(embedded) = embedded_std_source(&norm_rel) {
            return Ok(ResolvedImport::Embedded {
                std_rel: norm_rel.clone(),
                display_path: norm_rel,
                source: embedded,
            });
        }

        return Err(Box::new(Diagnostic::error(
            DiagnosticPhase::Parser,
            "E2002",
            imp.span.clone(),
            format!("No se pudo resolver el módulo estándar '{raw_rel}'"),
        )));
    }

    // Importación relativa al archivo que la declara.
    let rel_path = Path::new(&raw_rel);
    let cand = if rel_path.is_absolute() {
        rel_path.to_path_buf()
    } else {
        let base_dir = importing_file
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        base_dir.join(rel_path)
    };

    if !cand.is_file() {
        return Err(Box::new(Diagnostic::error(
            DiagnosticPhase::Parser,
            "E2002",
            imp.span.clone(),
            format!("No se encontró el archivo importado '{raw_rel}'"),
        )));
    }

    let canonical = fs::canonicalize(&cand).unwrap_or_else(|_| cand.clone());
    let source = fs::read_to_string(&canonical).map_err(|e| {
        Box::new(Diagnostic::error(
            DiagnosticPhase::Parser,
            "E2002",
            imp.span.clone(),
            format!("Error al leer '{}': {e}", cand.display()),
        ))
    })?;
    Ok(ResolvedImport::Disk {
        canonical,
        display_path: cand.to_string_lossy().into_owned(),
        source,
    })
}

struct ImportLoader<'a> {
    input_root: &'a Path,
    format: OutputFormat,
    active: Vec<(ModuleKey, String)>,
    completed: HashSet<ModuleKey>,
    items: Vec<Item>,
    sources: Vec<(String, String)>,
}

impl<'a> ImportLoader<'a> {
    fn load_module(
        &mut self,
        key: ModuleKey,
        display_path: String,
        importing_path: &Path,
        src: String,
        span_for_cycle: Option<&Span>,
        err: &mut dyn Write,
    ) -> bool {
        if self.active.iter().any(|(k, _)| k == &key) {
            let mut chain: Vec<&str> = self.active.iter().map(|(_, p)| p.as_str()).collect();
            chain.push(&display_path);
            let span = span_for_cycle
                .cloned()
                .unwrap_or_else(|| Span::synthetic(&display_path));
            let diag = Diagnostic::error(
                DiagnosticPhase::Parser,
                "E2002",
                span,
                format!("Ciclo de importación detectado: {}", chain.join(" -> ")),
            );
            let _ = write_diagnostics(&[diag], self.format, err);
            return false;
        }

        if self.completed.contains(&key) {
            return true;
        }

        let parsed = parse(&display_path, &src);
        if !parsed.is_ok() {
            let _ = write_diagnostics(&parsed.diagnostics, self.format, err);
            return false;
        }

        self.active.push((key.clone(), display_path.clone()));

        for imp in &parsed.program.imports {
            let resolved = match resolve_import(imp, importing_path, self.input_root) {
                Ok(r) => r,
                Err(diag) => {
                    self.active.pop();
                    let _ = write_diagnostics(&[*diag], self.format, err);
                    return false;
                }
            };
            let ok = match resolved {
                ResolvedImport::Disk {
                    canonical,
                    display_path: dep_display,
                    source: dep_src,
                } => {
                    let next_path = canonical.clone();
                    self.load_module(
                        ModuleKey::Disk(canonical),
                        dep_display,
                        &next_path,
                        dep_src,
                        Some(&imp.span),
                        err,
                    )
                }
                ResolvedImport::Embedded {
                    std_rel,
                    display_path: dep_display,
                    source: dep_src,
                } => {
                    let virtual_path = PathBuf::from(&std_rel);
                    self.load_module(
                        ModuleKey::EmbeddedStd(std_rel),
                        dep_display,
                        &virtual_path,
                        dep_src.to_string(),
                        Some(&imp.span),
                        err,
                    )
                }
            };
            if !ok {
                self.active.pop();
                return false;
            }
        }

        self.active.pop();
        self.completed.insert(key);
        self.items.extend(parsed.program.items);
        self.sources.push((display_path, src));
        true
    }
}

fn load_program_with_imports(
    file: &str,
    format: OutputFormat,
    err: &mut dyn Write,
) -> Option<(Program, Vec<(String, String)>)> {
    let src = match fs::read_to_string(file) {
        Ok(content) => content,
        Err(e) => {
            let _ = writeln!(err, "Error al leer '{file}': {e}");
            return None;
        }
    };

    let root_path = Path::new(file);
    let canonical_root = fs::canonicalize(root_path).unwrap_or_else(|_| root_path.to_path_buf());
    let mut loader = ImportLoader {
        input_root: root_path,
        format,
        active: Vec::new(),
        completed: HashSet::new(),
        items: Vec::new(),
        sources: Vec::new(),
    };

    if !loader.load_module(
        ModuleKey::Disk(canonical_root),
        file.to_string(),
        root_path,
        src,
        None,
        err,
    ) {
        return None;
    }

    Some((
        Program {
            imports: Vec::new(),
            items: loader.items,
        },
        loader.sources,
    ))
}

fn load_and_verify(
    file: &str,
    format: OutputFormat,
    cache_path: Option<&str>,
    err: &mut dyn Write,
) -> Option<(HirModule, VerifyReport)> {
    let (program, loaded_sources) = load_program_with_imports(file, format, err)?;

    let hir = lower_and_check(&program);
    if !hir.is_ok() {
        let _ = write_diagnostics(&hir.diagnostics, format, err);
        return None;
    }

    let mut smg = match cache_path {
        Some(path) => match SemanticGraph::open(Path::new(path)) {
            Ok(g) => g,
            Err(e) => {
                let diag = e.to_diagnostic(file);
                let _ = write_diagnostics(&[diag], format, err);
                return None;
            }
        },
        None => SemanticGraph::in_memory(),
    };
    for (path, src) in &loaded_sources {
        smg.register_source(path, src);
    }

    let report = Verifier::with_auto_backend().verify_module(&hir.module, &mut smg);

    if cache_path.is_some() {
        if let Err(e) = smg.save() {
            let diag = e.to_diagnostic(file);
            let _ = write_diagnostics(&[diag], format, err);
            return None;
        }
    }

    let _ = write_diagnostics(&report.diagnostics, format, err);

    Some((hir.module, report))
}

fn default_output_path(file: &str, crate_type: CrateType, codegen: CodegenBackend) -> PathBuf {
    let input = Path::new(file);
    let parent = input.parent().unwrap_or_else(|| Path::new(""));
    let stem = input
        .file_stem()
        .and_then(|s| s.to_str())
        .filter(|s| !s.is_empty())
        .unwrap_or("output");
    let file_name = match (crate_type, codegen) {
        (CrateType::Bin, _) => format!("{stem}{}", std::env::consts::EXE_SUFFIX),
        (CrateType::Lib, CodegenBackend::Rust) => format!("lib{stem}.rlib"),
        (CrateType::Lib, CodegenBackend::Cranelift) => {
            format!("{stem}.{}", object_file_extension())
        }
    };
    if parent.as_os_str().is_empty() {
        PathBuf::from(file_name)
    } else {
        parent.join(file_name)
    }
}

fn generate_bin_source(module: &HirModule, require_main: bool) -> Result<String, CodegenError> {
    let main_fn = module.get(&NodeId::from("main")).and_then(|node| {
        if node.hot_module.is_some() {
            return None;
        }
        match &node.kind {
            HirNodeKind::Function(f) => Some(f),
            _ => None,
        }
    });

    match main_fn {
        Some(f) if !f.params.is_empty() => Err(CodegenError::Unsupported(
            "La función 'main' no puede recibir parámetros".to_string(),
        )),
        Some(f) if f.return_type.is_none() => {
            let generated = generate_rust(module)?;
            Ok(format!("#![allow(dead_code)]\n{generated}"))
        }
        Some(_) => {
            let generated = generate_rust(module)?;
            Ok(format!(
                "#[allow(dead_code)]\nmod __blodus_program {{\n{generated}\n}}\n\nfn main() {{\n    println!(\"{{:?}}\", __blodus_program::main());\n}}\n"
            ))
        }
        None if require_main => Err(CodegenError::Unsupported(
            "Se requiere una función 'main' de nivel superior sin parámetros".to_string(),
        )),
        None => generate_rust_with_options(
            module,
            &CodegenOptions {
                include_proof_comments: true,
                main_body: Some(String::new()),
            },
        ),
    }
}

fn run_slice(
    file: &str,
    node_id: &str,
    format: OutputFormat,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> i32 {
    let Some((program, loaded_sources)) = load_program_with_imports(file, format, err) else {
        return 1;
    };

    let hir = lower_and_check(&program);
    if !hir.is_ok() {
        let _ = write_diagnostics(&hir.diagnostics, format, err);
        return 1;
    }

    let mut smg = SemanticGraph::in_memory();
    for (path, src) in &loaded_sources {
        smg.register_source(path, src);
    }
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
            let full_tokens: usize = loaded_sources
                .iter()
                .map(|(_, src)| estimate_tokens(src))
                .sum();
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

fn run_verify(
    file: &str,
    format: OutputFormat,
    cache_path: Option<&str>,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> i32 {
    let Some((_module, report)) = load_and_verify(file, format, cache_path, err) else {
        return 1;
    };

    let verified = report.count(NodeStatus::Verified);
    let cached = report.count(NodeStatus::Cached);
    let failed = report.count(NodeStatus::Failed);
    let unsupported = report.count(NodeStatus::Unsupported);
    let skipped = report.count(NodeStatus::Skipped);
    let status = if report.is_ok() { "ok" } else { "error" };

    match format {
        OutputFormat::Text => {
            let _ = writeln!(
                out,
                "verificados: {verified}, desde caché: {cached}, fallidos: {failed}, no soportados: {unsupported}, omitidos: {skipped} (backend: {})",
                report.backend
            );
        }
        OutputFormat::Json => {
            let _ = writeln!(
                out,
                "{{\"status\":\"{status}\",\"verified\":{verified},\"cached\":{cached},\"failed\":{failed},\"unsupported\":{unsupported},\"skipped\":{skipped},\"backend\":{}}}",
                json_str(report.backend)
            );
        }
    }

    if report.is_ok() {
        0
    } else {
        1
    }
}

fn run_check(
    file: &str,
    format: OutputFormat,
    cache_path: Option<&str>,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> i32 {
    let Some((_module, report)) = load_and_verify(file, format, cache_path, err) else {
        return 1;
    };

    let nodes = report.nodes.len();
    let verified = report.count(NodeStatus::Verified);
    let cached = report.count(NodeStatus::Cached);
    let failed = report.count(NodeStatus::Failed);
    let unsupported = report.count(NodeStatus::Unsupported);
    let skipped = report.count(NodeStatus::Skipped);
    let status = if report.is_ok() { "ok" } else { "error" };

    match format {
        OutputFormat::Text => {
            let _ = writeln!(
                out,
                "check {status}: nodos={nodes}, verificados={verified}, desde caché={cached}, fallidos={failed}, no soportados={unsupported}, omitidos={skipped} (backend: {})",
                report.backend
            );
        }
        OutputFormat::Json => {
            let _ = writeln!(
                out,
                "{{\"status\":\"{status}\",\"command\":\"check\",\"nodes\":{nodes},\"verified\":{verified},\"cached\":{cached},\"failed\":{failed},\"unsupported\":{unsupported},\"skipped\":{skipped},\"backend\":{}}}",
                json_str(report.backend)
            );
        }
    }

    if report.is_ok() {
        0
    } else {
        1
    }
}

#[allow(clippy::too_many_arguments)]
fn run_build(
    file: &str,
    out_override: Option<&str>,
    crate_type: CrateType,
    codegen: CodegenBackend,
    emit_rs: Option<&str>,
    format: OutputFormat,
    cache_path: Option<&str>,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> i32 {
    let Some((module, report)) = load_and_verify(file, format, cache_path, err) else {
        return 1;
    };
    if !report.is_ok() {
        return 1;
    }

    let out_path = match out_override {
        Some(path) => PathBuf::from(path),
        None => default_output_path(file, crate_type, codegen),
    };

    let mut object_path_for_json: Option<PathBuf> = None;

    match codegen {
        CodegenBackend::Rust => {
            let rust_src = match crate_type {
                CrateType::Bin => match generate_bin_source(&module, false) {
                    Ok(src) => src,
                    Err(e) => {
                        let _ = write_diagnostics(&[e.to_diagnostic(file)], format, err);
                        return 1;
                    }
                },
                CrateType::Lib => match generate_rust(&module) {
                    Ok(src) => src,
                    Err(e) => {
                        let _ = write_diagnostics(&[e.to_diagnostic(file)], format, err);
                        return 1;
                    }
                },
            };

            if let Some(rs_path) = emit_rs {
                if let Some(parent) = Path::new(rs_path).parent() {
                    if !parent.as_os_str().is_empty() && !parent.exists() {
                        if let Err(e) = fs::create_dir_all(parent) {
                            let diag = CodegenError::Io(format!(
                                "no se pudo crear el directorio '{}': {e}",
                                parent.display()
                            ))
                            .to_diagnostic(file);
                            let _ = write_diagnostics(&[diag], format, err);
                            return 1;
                        }
                    }
                }
                if let Err(e) = fs::write(rs_path, &rust_src) {
                    let diag = CodegenError::Io(format!("no se pudo escribir '{rs_path}': {e}"))
                        .to_diagnostic(file);
                    let _ = write_diagnostics(&[diag], format, err);
                    return 1;
                }
            }

            if let Err(e) = compile_rust_source(&rust_src, &out_path, crate_type) {
                let _ = write_diagnostics(&[e.to_diagnostic(file)], format, err);
                return 1;
            }
        }
        CodegenBackend::Cranelift => match crate_type {
            CrateType::Bin => {
                let obj_path = out_path.with_extension(object_file_extension());
                if let Err(e) = build_executable(&module, &obj_path, &out_path) {
                    let _ = write_diagnostics(&[e.to_diagnostic(file)], format, err);
                    return 1;
                }
                object_path_for_json = Some(obj_path);
            }
            CrateType::Lib => {
                let bytes = match emit_object(&module, ObjectKind::Library) {
                    Ok(b) => b,
                    Err(e) => {
                        let _ = write_diagnostics(&[e.to_diagnostic(file)], format, err);
                        return 1;
                    }
                };
                if let Some(parent) = out_path.parent() {
                    if !parent.as_os_str().is_empty() && !parent.exists() {
                        if let Err(e) = fs::create_dir_all(parent) {
                            let diag = CodegenError::Io(format!(
                                "no se pudo crear el directorio '{}': {e}",
                                parent.display()
                            ))
                            .to_diagnostic(file);
                            let _ = write_diagnostics(&[diag], format, err);
                            return 1;
                        }
                    }
                }
                if let Err(e) = fs::write(&out_path, bytes) {
                    let diag = CodegenError::Io(format!(
                        "no se pudo escribir '{}': {e}",
                        out_path.display()
                    ))
                    .to_diagnostic(file);
                    let _ = write_diagnostics(&[diag], format, err);
                    return 1;
                }
                object_path_for_json = Some(out_path.clone());
            }
        },
    }

    let verified = report.count(NodeStatus::Verified);
    let cached = report.count(NodeStatus::Cached);
    let crate_type_str = match crate_type {
        CrateType::Bin => "bin",
        CrateType::Lib => "lib",
    };
    let codegen_str = codegen.as_str();
    let out_display = out_path.to_string_lossy();

    match format {
        OutputFormat::Text => {
            let _ = writeln!(
                out,
                "build ok: {out_display} (crate_type: {crate_type_str}, codegen: {codegen_str}, verificados: {verified}, desde caché: {cached}, backend: {})",
                report.backend
            );
        }
        OutputFormat::Json => {
            let object_field = match object_path_for_json {
                Some(ref p) => format!(",\"object\":{}", json_str(&p.to_string_lossy())),
                None => String::new(),
            };
            let _ = writeln!(
                out,
                "{{\"status\":\"ok\",\"command\":\"build\",\"output\":{},\"crate_type\":\"{crate_type_str}\",\"codegen\":\"{codegen_str}\"{object_field},\"verified\":{verified},\"cached\":{cached},\"backend\":{}}}",
                json_str(&out_display),
                json_str(report.backend)
            );
        }
    }

    0
}

fn run_program(
    file: &str,
    codegen: CodegenBackend,
    format: OutputFormat,
    cache_path: Option<&str>,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> i32 {
    let Some((module, report)) = load_and_verify(file, format, cache_path, err) else {
        return 1;
    };
    if !report.is_ok() {
        return 1;
    }

    let verified = report.count(NodeStatus::Verified);
    let cached = report.count(NodeStatus::Cached);
    let codegen_str = codegen.as_str();

    match codegen {
        CodegenBackend::Cranelift => {
            let (value, mut stdout_text) = match run_main_jit_with_stdout(&module) {
                Ok(res) => res,
                Err(e) => {
                    let _ = write_diagnostics(&[e.to_diagnostic(file)], format, err);
                    return 1;
                }
            };
            if let Some(v) = value {
                let _ = writeln!(stdout_text, "{v}");
            }
            match format {
                OutputFormat::Text => {
                    let _ = out.write_all(stdout_text.as_bytes());
                }
                OutputFormat::Json => {
                    let _ = writeln!(
                        out,
                        "{{\"status\":\"ok\",\"command\":\"run\",\"codegen\":\"{codegen_str}\",\"exit_code\":0,\"stdout\":{},\"stderr\":\"\",\"verified\":{verified},\"cached\":{cached},\"backend\":{}}}",
                        json_str(&stdout_text),
                        json_str(report.backend)
                    );
                }
            }
            0
        }
        CodegenBackend::Rust => {
            let rust_src = match generate_bin_source(&module, true) {
                Ok(src) => src,
                Err(e) => {
                    let _ = write_diagnostics(&[e.to_diagnostic(file)], format, err);
                    return 1;
                }
            };

            let seq = RUN_TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
            let exe_path = std::env::temp_dir().join(format!(
                "blodusc_run_{}_{seq}{}",
                std::process::id(),
                std::env::consts::EXE_SUFFIX
            ));
            let _guard = TempExeGuard(exe_path.clone());

            if let Err(e) = compile_rust_source(&rust_src, &exe_path, CrateType::Bin) {
                let _ = write_diagnostics(&[e.to_diagnostic(file)], format, err);
                return 1;
            }

            let output = match Command::new(&exe_path).output() {
                Ok(o) => o,
                Err(e) => {
                    let diag = CodegenError::Io(format!(
                        "no se pudo ejecutar '{}': {e}",
                        exe_path.display()
                    ))
                    .to_diagnostic(file);
                    let _ = write_diagnostics(&[diag], format, err);
                    return 1;
                }
            };

            let exit_code = output.status.code().unwrap_or(1);
            let status = if output.status.success() {
                "ok"
            } else {
                "error"
            };

            match format {
                OutputFormat::Text => {
                    let _ = out.write_all(&output.stdout);
                    let _ = err.write_all(&output.stderr);
                }
                OutputFormat::Json => {
                    let child_stdout = String::from_utf8_lossy(&output.stdout);
                    let child_stderr = String::from_utf8_lossy(&output.stderr);
                    let _ = writeln!(
                        out,
                        "{{\"status\":\"{status}\",\"command\":\"run\",\"codegen\":\"{codegen_str}\",\"exit_code\":{exit_code},\"stdout\":{},\"stderr\":{},\"verified\":{verified},\"cached\":{cached},\"backend\":{}}}",
                        json_str(&child_stdout),
                        json_str(&child_stderr),
                        json_str(report.backend)
                    );
                }
            }

            exit_code
        }
    }
}

fn parse_common_flags(flags: &[String]) -> Option<(OutputFormat, Option<&str>)> {
    let mut format = OutputFormat::Text;
    let mut cache_path: Option<&str> = None;
    for flag in flags {
        if flag == "--format=json" {
            format = OutputFormat::Json;
        } else if flag == "--format=text" {
            format = OutputFormat::Text;
        } else {
            let path = flag.strip_prefix("--cache=")?;
            cache_path = Some(path);
        }
    }
    Some((format, cache_path))
}

fn parse_run_flags(flags: &[String]) -> Option<(OutputFormat, Option<&str>, CodegenBackend)> {
    let mut format = OutputFormat::Text;
    let mut cache_path: Option<&str> = None;
    let mut codegen = CodegenBackend::Rust;
    for flag in flags {
        if flag == "--format=json" {
            format = OutputFormat::Json;
        } else if flag == "--format=text" {
            format = OutputFormat::Text;
        } else if let Some(path) = flag.strip_prefix("--cache=") {
            cache_path = Some(path);
        } else {
            let backend = flag.strip_prefix("--backend=")?;
            codegen = parse_backend(backend)?;
        }
    }
    Some((format, cache_path, codegen))
}

fn run(args: &[String], out: &mut dyn Write, err: &mut dyn Write) -> i32 {
    if args.is_empty() || (args.len() == 1 && args[0] == "--version") {
        let _ = writeln!(out, "{}", version_banner());
        return 0;
    }

    match args[0].as_str() {
        "slice" => {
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
            run_slice(&args[1], &args[2], format, out, err)
        }
        "verify" => {
            if args.len() < 2 {
                write_usage(err);
                return 2;
            }
            let Some((format, cache_path)) = parse_common_flags(&args[2..]) else {
                write_usage(err);
                return 2;
            };
            run_verify(&args[1], format, cache_path, out, err)
        }
        "check" => {
            if args.len() < 2 {
                write_usage(err);
                return 2;
            }
            let Some((format, cache_path)) = parse_common_flags(&args[2..]) else {
                write_usage(err);
                return 2;
            };
            run_check(&args[1], format, cache_path, out, err)
        }
        "build" => {
            if args.len() < 2 {
                write_usage(err);
                return 2;
            }
            let file = &args[1];
            let mut out_override: Option<&str> = None;
            let mut crate_type = CrateType::Bin;
            let mut codegen = CodegenBackend::Rust;
            let mut emit_rs: Option<&str> = None;
            let mut format = OutputFormat::Text;
            let mut cache_path: Option<&str> = None;

            let mut i = 2;
            while i < args.len() {
                let flag = args[i].as_str();
                if flag == "-o" {
                    let Some(next) = args.get(i + 1) else {
                        write_usage(err);
                        return 2;
                    };
                    out_override = Some(next.as_str());
                    i += 2;
                    continue;
                } else if let Some(path) = flag.strip_prefix("--out=") {
                    out_override = Some(path);
                } else if let Some(ct) = flag.strip_prefix("--crate-type=") {
                    crate_type = match ct {
                        "bin" => CrateType::Bin,
                        "lib" => CrateType::Lib,
                        _ => {
                            write_usage(err);
                            return 2;
                        }
                    };
                } else if let Some(backend) = flag.strip_prefix("--backend=") {
                    let Some(parsed) = parse_backend(backend) else {
                        write_usage(err);
                        return 2;
                    };
                    codegen = parsed;
                } else if let Some(path) = flag.strip_prefix("--emit-rs=") {
                    emit_rs = Some(path);
                } else if flag == "--format=json" {
                    format = OutputFormat::Json;
                } else if flag == "--format=text" {
                    format = OutputFormat::Text;
                } else if let Some(path) = flag.strip_prefix("--cache=") {
                    cache_path = Some(path);
                } else {
                    write_usage(err);
                    return 2;
                }
                i += 1;
            }
            if codegen == CodegenBackend::Cranelift && emit_rs.is_some() {
                write_usage(err);
                return 2;
            }
            run_build(
                file,
                out_override,
                crate_type,
                codegen,
                emit_rs,
                format,
                cache_path,
                out,
                err,
            )
        }
        "run" => {
            if args.len() < 2 {
                write_usage(err);
                return 2;
            }
            let Some((format, cache_path, codegen)) = parse_run_flags(&args[2..]) else {
                write_usage(err);
                return 2;
            };
            run_program(&args[1], codegen, format, cache_path, out, err)
        }
        _ => {
            write_usage(err);
            2
        }
    }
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
    use std::process::Command;

    use super::{run, version_banner};

    struct TempCleanup(Vec<PathBuf>);

    impl Drop for TempCleanup {
        fn drop(&mut self) {
            for path in &self.0 {
                let _ = fs::remove_file(path);
            }
        }
    }

    fn temp_path(label: &str, ext: &str) -> PathBuf {
        std::env::temp_dir().join(format!("blodus_cli_{}_{}.{ext}", std::process::id(), label))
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
        assert_eq!(version_banner(), "blodusc 0.3.0");
    }

    #[test]
    fn slice_text_outputs_target_body_and_dependency_stub_only() {
        let path = temp_path("text", "bld");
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
        let path = temp_path("json", "bld");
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
        let path = temp_path("missing", "bld");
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
    fn verify_valid_file_returns_0() {
        let path = temp_path("verify_ok", "bld");
        fs::write(
            &path,
            "fn inc(x: i32) -> i32 uses(none) requires x >= 0 && x < 1000 ensures result > x { return x + 1; }",
        )
        .unwrap();

        let args = vec![
            "verify".to_string(),
            path.to_string_lossy().into_owned(),
            "--format=json".to_string(),
        ];
        let mut out = Vec::new();
        let mut err = Vec::new();
        let code = run(&args, &mut out, &mut err);
        let _ = fs::remove_file(&path);

        assert_eq!(code, 0, "stderr: {}", String::from_utf8_lossy(&err));
        let stdout = String::from_utf8(out).unwrap();
        assert!(stdout.contains("\"verified\":1"), "stdout: {stdout}");
    }

    #[test]
    fn verify_broken_contract_emits_e4001_json_counterexample() {
        let path = temp_path("verify_bad", "bld");
        fs::write(
            &path,
            "fn dec(x: i32) -> i32 uses(none) requires x > -1000 && x < 1000 ensures result > x { return x - 1; }",
        )
        .unwrap();

        let args = vec![
            "verify".to_string(),
            path.to_string_lossy().into_owned(),
            "--format=json".to_string(),
        ];
        let mut out = Vec::new();
        let mut err = Vec::new();
        let code = run(&args, &mut out, &mut err);
        let _ = fs::remove_file(&path);

        assert_eq!(code, 1);
        let stderr = String::from_utf8(err).unwrap();
        assert!(stderr.contains("\"code\":\"E4001\""), "stderr: {stderr}");
        assert!(stderr.contains("\"counterexample\":{"), "stderr: {stderr}");
    }

    #[test]
    fn verify_uses_redb_cache_on_second_run() {
        let bld = temp_path("verify_cache", "bld");
        let db = temp_path("verify_cache", "redb");
        let _ = fs::remove_file(&db);
        fs::write(
            &bld,
            "fn inc(x: i32) -> i32 uses(none) requires x >= 0 && x < 1000 ensures result > x { return x + 1; }",
        )
        .unwrap();

        let cache_flag = format!("--cache={}", db.to_string_lossy());
        let args = vec![
            "verify".to_string(),
            bld.to_string_lossy().into_owned(),
            "--format=json".to_string(),
            cache_flag,
        ];

        let mut out1 = Vec::new();
        let mut err1 = Vec::new();
        assert_eq!(run(&args, &mut out1, &mut err1), 0);
        assert!(String::from_utf8(out1).unwrap().contains("\"verified\":1"));

        let mut out2 = Vec::new();
        let mut err2 = Vec::new();
        assert_eq!(run(&args, &mut out2, &mut err2), 0);
        assert!(String::from_utf8(out2).unwrap().contains("\"cached\":1"));

        let _ = fs::remove_file(&bld);
        let _ = fs::remove_file(&db);
    }

    #[test]
    fn bad_usage_returns_2() {
        let args = vec!["desconocido".to_string()];
        let mut out = Vec::new();
        let mut err = Vec::new();
        let code = run(&args, &mut out, &mut err);
        assert_eq!(code, 2);
    }

    #[test]
    fn check_valid_file_text_and_json() {
        let path = temp_path("check_ok", "bld");
        let _cleanup = TempCleanup(vec![path.clone()]);
        fs::write(
            &path,
            "fn inc(x: i32) -> i32 uses(none) requires x >= 0 && x < 1000 ensures result > x { return x + 1; }",
        )
        .unwrap();

        let mut out_text = Vec::new();
        let mut err_text = Vec::new();
        let code_text = run(
            &[
                "check".to_string(),
                path.to_string_lossy().into_owned(),
                "--format=text".to_string(),
            ],
            &mut out_text,
            &mut err_text,
        );
        assert_eq!(
            code_text,
            0,
            "stderr: {}",
            String::from_utf8_lossy(&err_text)
        );
        let text = String::from_utf8(out_text).unwrap();
        assert!(
            text.starts_with("check ok: nodos=1, verificados=1,"),
            "text: {text}"
        );

        let mut out_json = Vec::new();
        let mut err_json = Vec::new();
        let code_json = run(
            &[
                "check".to_string(),
                path.to_string_lossy().into_owned(),
                "--format=json".to_string(),
            ],
            &mut out_json,
            &mut err_json,
        );
        assert_eq!(
            code_json,
            0,
            "stderr: {}",
            String::from_utf8_lossy(&err_json)
        );
        let json = String::from_utf8(out_json).unwrap();
        assert!(json.contains("\"status\":\"ok\""), "json: {json}");
        assert!(json.contains("\"command\":\"check\""), "json: {json}");
        assert!(json.contains("\"nodes\":1"), "json: {json}");
        assert!(json.contains("\"verified\":1"), "json: {json}");
    }

    #[test]
    fn check_fails_on_effect_violation_and_broken_contract() {
        let eff_path = temp_path("check_e3001", "bld");
        let contract_path = temp_path("check_e4001", "bld");
        let _cleanup = TempCleanup(vec![eff_path.clone(), contract_path.clone()]);

        fs::write(
            &eff_path,
            r#"
fn impura() uses(io) {
    return;
}

fn pura() uses(none) {
    impura();
}
"#,
        )
        .unwrap();

        let mut out1 = Vec::new();
        let mut err1 = Vec::new();
        let code1 = run(
            &[
                "check".to_string(),
                eff_path.to_string_lossy().into_owned(),
                "--format=json".to_string(),
            ],
            &mut out1,
            &mut err1,
        );
        assert_eq!(code1, 1);
        let stderr1 = String::from_utf8(err1).unwrap();
        assert!(stderr1.contains("\"code\":\"E3001\""), "stderr1: {stderr1}");

        fs::write(
            &contract_path,
            "fn dec(x: i32) -> i32 uses(none) requires x > -1000 && x < 1000 ensures result > x { return x - 1; }",
        )
        .unwrap();

        let mut out2 = Vec::new();
        let mut err2 = Vec::new();
        let code2 = run(
            &[
                "check".to_string(),
                contract_path.to_string_lossy().into_owned(),
                "--format=json".to_string(),
            ],
            &mut out2,
            &mut err2,
        );
        assert_eq!(code2, 1);
        let stderr2 = String::from_utf8(err2).unwrap();
        assert!(stderr2.contains("\"code\":\"E4001\""), "stderr2: {stderr2}");
        let stdout2 = String::from_utf8(out2).unwrap();
        assert!(
            stdout2.contains("\"status\":\"error\""),
            "stdout2: {stdout2}"
        );
        assert!(
            stdout2.contains("\"command\":\"check\""),
            "stdout2: {stdout2}"
        );
    }

    #[test]
    fn build_compiles_verified_bld_to_real_exe_and_runs() {
        let bld = temp_path("build_exe", "bld");
        let exe = std::env::temp_dir().join(format!(
            "blodus_cli_{}_build_exe{}",
            std::process::id(),
            std::env::consts::EXE_SUFFIX
        ));
        let rs = temp_path("build_exe", "rs");
        let _cleanup = TempCleanup(vec![bld.clone(), exe.clone(), rs.clone()]);

        fs::write(
            &bld,
            r#"
fn sumar(a: i32, b: i32) -> i32
    uses(none)
    requires a >= 0 && a <= 100 && b >= 0 && b <= 100
    ensures result == a + b
{
    return a + b;
}

fn main() -> i32 uses(none) {
    return sumar(19, 23);
}
"#,
        )
        .unwrap();

        let mut out = Vec::new();
        let mut err = Vec::new();
        let code = run(
            &[
                "build".to_string(),
                bld.to_string_lossy().into_owned(),
                "-o".to_string(),
                exe.to_string_lossy().into_owned(),
                format!("--emit-rs={}", rs.to_string_lossy()),
                "--format=json".to_string(),
            ],
            &mut out,
            &mut err,
        );
        assert_eq!(code, 0, "stderr: {}", String::from_utf8_lossy(&err));
        assert!(exe.exists(), "no se creó el ejecutable {}", exe.display());
        assert!(
            rs.exists(),
            "no se creó el archivo --emit-rs {}",
            rs.display()
        );

        let stdout_json = String::from_utf8(out).unwrap();
        assert!(
            stdout_json.contains("\"status\":\"ok\""),
            "stdout: {stdout_json}"
        );
        assert!(
            stdout_json.contains("\"command\":\"build\""),
            "stdout: {stdout_json}"
        );
        assert!(
            stdout_json.contains("\"crate_type\":\"bin\""),
            "stdout: {stdout_json}"
        );

        let child = Command::new(&exe).output().expect("ejecutar binario");
        assert!(
            child.status.success(),
            "stderr: {}",
            String::from_utf8_lossy(&child.stderr)
        );
        let child_stdout = String::from_utf8_lossy(&child.stdout);
        assert!(
            child_stdout.contains("42"),
            "stdout inesperado: {child_stdout}"
        );
    }

    #[test]
    fn build_refuses_broken_contract_without_creating_exe() {
        let bld = temp_path("build_broken", "bld");
        let exe = std::env::temp_dir().join(format!(
            "blodus_cli_{}_build_broken{}",
            std::process::id(),
            std::env::consts::EXE_SUFFIX
        ));
        let _ = fs::remove_file(&exe);
        let _cleanup = TempCleanup(vec![bld.clone(), exe.clone()]);

        fs::write(
            &bld,
            r#"
fn mala(x: i32) -> i32
    uses(none)
    requires x > -100 && x < 100
    ensures result > x
{
    return x - 1;
}

fn main() -> i32 uses(none) {
    return mala(10);
}
"#,
        )
        .unwrap();

        let mut out = Vec::new();
        let mut err = Vec::new();
        let code = run(
            &[
                "build".to_string(),
                bld.to_string_lossy().into_owned(),
                format!("--out={}", exe.to_string_lossy()),
                "--format=json".to_string(),
            ],
            &mut out,
            &mut err,
        );
        assert_eq!(code, 1);
        let stderr = String::from_utf8(err).unwrap();
        assert!(stderr.contains("\"code\":\"E4001\""), "stderr: {stderr}");
        assert!(
            !exe.exists(),
            "no debe crearse el ejecutable si falla la verificación"
        );
    }

    #[test]
    fn build_lib_compiles_rfc_example_b_to_rlib() {
        let bld = temp_path("build_rfc_b", "bld");
        let rlib = temp_path("libbuild_rfc_b", "rlib");
        let _ = fs::remove_file(&rlib);
        let _cleanup = TempCleanup(vec![bld.clone(), rlib.clone()]);

        fs::write(
            &bld,
            r#"
hot_module filtro_trafico {
    type Paquete = struct {
        origen_ip: u128,
        entropia: f32 where self >= 0.0 && self <= 8.0,
        tamanio: u16
    };

    fn evaluar_amenaza(p: read Paquete, tasa_rafaga: u32) -> Accion
        uses(none)
        requires p.tamanio <= 1500
        ensures (tasa_rafaga > 10000 && p.entropia > 7.5) ==> result == Accion::Aislar
    {
        if tasa_rafaga > 10000 && p.entropia > 7.5 {
            return Accion::Aislar;
        }
        return Accion::Permitir;
    }
}
"#,
        )
        .unwrap();

        let mut out = Vec::new();
        let mut err = Vec::new();
        let code = run(
            &[
                "build".to_string(),
                bld.to_string_lossy().into_owned(),
                "--crate-type=lib".to_string(),
                "-o".to_string(),
                rlib.to_string_lossy().into_owned(),
                "--format=text".to_string(),
            ],
            &mut out,
            &mut err,
        );
        assert_eq!(code, 0, "stderr: {}", String::from_utf8_lossy(&err));
        assert!(rlib.exists(), "no se generó el archivo .rlib");
        let stdout = String::from_utf8(out).unwrap();
        assert!(stdout.starts_with("build ok:"), "stdout: {stdout}");
        assert!(stdout.contains("crate_type: lib"), "stdout: {stdout}");
    }

    #[test]
    fn run_executes_verified_program_text_and_json() {
        let unit_bld = temp_path("run_unit", "bld");
        let val_bld = temp_path("run_val", "bld");
        let _cleanup = TempCleanup(vec![unit_bld.clone(), val_bld.clone()]);

        fs::write(
            &unit_bld,
            r#"
fn main() uses(none) {
    let x: i32 = 42;
    if x > 0 {
        return;
    }
}
"#,
        )
        .unwrap();

        let mut out_unit = Vec::new();
        let mut err_unit = Vec::new();
        let code_unit = run(
            &[
                "run".to_string(),
                unit_bld.to_string_lossy().into_owned(),
                "--format=text".to_string(),
            ],
            &mut out_unit,
            &mut err_unit,
        );
        assert_eq!(
            code_unit,
            0,
            "stderr: {}",
            String::from_utf8_lossy(&err_unit)
        );

        fs::write(
            &val_bld,
            r#"
fn main() -> i32 uses(none) {
    return 42;
}
"#,
        )
        .unwrap();

        let mut out_text = Vec::new();
        let mut err_text = Vec::new();
        let code_text = run(
            &[
                "run".to_string(),
                val_bld.to_string_lossy().into_owned(),
                "--format=text".to_string(),
            ],
            &mut out_text,
            &mut err_text,
        );
        assert_eq!(
            code_text,
            0,
            "stderr: {}",
            String::from_utf8_lossy(&err_text)
        );
        let text = String::from_utf8(out_text).unwrap();
        assert!(text.contains("42"), "text: {text}");

        let mut out_json = Vec::new();
        let mut err_json = Vec::new();
        let code_json = run(
            &[
                "run".to_string(),
                val_bld.to_string_lossy().into_owned(),
                "--format=json".to_string(),
            ],
            &mut out_json,
            &mut err_json,
        );
        assert_eq!(
            code_json,
            0,
            "stderr: {}",
            String::from_utf8_lossy(&err_json)
        );
        let json = String::from_utf8(out_json).unwrap();
        assert!(json.contains("\"status\":\"ok\""), "json: {json}");
        assert!(json.contains("\"command\":\"run\""), "json: {json}");
        assert!(json.contains("\"exit_code\":0"), "json: {json}");
        assert!(json.contains("42"), "json: {json}");
    }

    #[test]
    fn run_without_main_emits_e6001() {
        let bld = temp_path("run_no_main", "bld");
        let _cleanup = TempCleanup(vec![bld.clone()]);
        fs::write(
            &bld,
            "fn helper(x: i32) -> i32 uses(none) requires x >= 0 && x < 100 ensures result == x + 1 { return x + 1; }",
        )
        .unwrap();

        let mut out = Vec::new();
        let mut err = Vec::new();
        let code = run(
            &[
                "run".to_string(),
                bld.to_string_lossy().into_owned(),
                "--format=json".to_string(),
            ],
            &mut out,
            &mut err,
        );
        assert_eq!(code, 1);
        let stderr = String::from_utf8(err).unwrap();
        assert!(stderr.contains("\"code\":\"E6001\""), "stderr: {stderr}");
    }

    #[test]
    fn run_cranelift_matches_rust_backend() {
        let bld = temp_path("run_cl_match", "bld");
        let _cleanup = TempCleanup(vec![bld.clone()]);
        fs::write(
            &bld,
            r#"
fn sumar(a: i32, b: i32) -> i32
    uses(none)
    requires a >= 0 && a <= 100 && b >= 0 && b <= 100
    ensures result == a + b
{
    return a + b;
}

fn main() -> i32
    uses(none)
    ensures result == 42
{
    return sumar(20, 22);
}
"#,
        )
        .unwrap();

        let mut out_rs = Vec::new();
        let mut err_rs = Vec::new();
        assert_eq!(
            run(
                &[
                    "run".to_string(),
                    bld.to_string_lossy().into_owned(),
                    "--backend=rust".to_string(),
                ],
                &mut out_rs,
                &mut err_rs,
            ),
            0,
            "stderr_rs: {}",
            String::from_utf8_lossy(&err_rs)
        );

        let mut out_cl = Vec::new();
        let mut err_cl = Vec::new();
        assert_eq!(
            run(
                &[
                    "run".to_string(),
                    bld.to_string_lossy().into_owned(),
                    "--backend=cranelift".to_string(),
                ],
                &mut out_cl,
                &mut err_cl,
            ),
            0,
            "stderr_cl: {}",
            String::from_utf8_lossy(&err_cl)
        );

        let rs_text = String::from_utf8(out_rs).unwrap();
        let cl_text = String::from_utf8(out_cl).unwrap();
        assert_eq!(cl_text, "42\n");
        assert_eq!(cl_text, rs_text);
    }

    #[test]
    fn run_cranelift_json_reports_codegen() {
        let bld = temp_path("run_cl_json", "bld");
        let _cleanup = TempCleanup(vec![bld.clone()]);
        fs::write(&bld, "fn main() -> i32 uses(none) { return 42; }").unwrap();

        let mut out = Vec::new();
        let mut err = Vec::new();
        let code = run(
            &[
                "run".to_string(),
                bld.to_string_lossy().into_owned(),
                "--backend=cranelift".to_string(),
                "--format=json".to_string(),
            ],
            &mut out,
            &mut err,
        );
        assert_eq!(code, 0, "stderr: {}", String::from_utf8_lossy(&err));
        let json = String::from_utf8(out).unwrap();
        assert!(json.contains("\"codegen\":\"cranelift\""), "json: {json}");
        assert!(json.contains("\"status\":\"ok\""), "json: {json}");
        assert!(json.contains("42"), "json: {json}");
    }

    #[test]
    fn build_cranelift_links_native_exe_and_runs() {
        let bld = temp_path("build_cl_exe", "bld");
        let exe = std::env::temp_dir().join(format!(
            "blodus_cli_{}_build_cl_exe{}",
            std::process::id(),
            std::env::consts::EXE_SUFFIX
        ));
        let obj = exe.with_extension(blodus_codegen_cranelift::object_file_extension());
        let _cleanup = TempCleanup(vec![bld.clone(), exe.clone(), obj.clone()]);

        fs::write(
            &bld,
            r#"
fn sumar(a: i32, b: i32) -> i32
    uses(none)
    requires a >= 0 && a <= 100 && b >= 0 && b <= 100
    ensures result == a + b
{
    return a + b;
}
fn main() -> i32 uses(none) {
    return sumar(20, 22);
}
"#,
        )
        .unwrap();

        let mut out = Vec::new();
        let mut err = Vec::new();
        let code = run(
            &[
                "build".to_string(),
                bld.to_string_lossy().into_owned(),
                "--backend=cranelift".to_string(),
                "-o".to_string(),
                exe.to_string_lossy().into_owned(),
                "--format=json".to_string(),
            ],
            &mut out,
            &mut err,
        );
        assert_eq!(code, 0, "stderr: {}", String::from_utf8_lossy(&err));
        assert!(obj.exists(), "expected object file {}", obj.display());
        assert!(exe.exists(), "expected exe {}", exe.display());

        let json = String::from_utf8(out).unwrap();
        assert!(json.contains("\"codegen\":\"cranelift\""), "json: {json}");
        assert!(json.contains("\"object\":"), "json: {json}");

        let child = Command::new(&exe).output().expect("execute cranelift exe");
        assert!(
            child.status.success(),
            "stderr: {}",
            String::from_utf8_lossy(&child.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&child.stdout).trim(), "42");
    }

    #[test]
    fn invalid_backend_returns_2() {
        let mut out = Vec::new();
        let mut err = Vec::new();
        assert_eq!(
            run(
                &[
                    "run".to_string(),
                    "x.bld".to_string(),
                    "--backend=llvm".to_string(),
                ],
                &mut out,
                &mut err,
            ),
            2
        );
        assert_eq!(
            run(
                &[
                    "build".to_string(),
                    "x.bld".to_string(),
                    "--backend=llvm".to_string(),
                ],
                &mut out,
                &mut err,
            ),
            2
        );
    }

    #[test]
    fn build_cranelift_rejects_emit_rs_returns_2() {
        let mut out = Vec::new();
        let mut err = Vec::new();
        let code = run(
            &[
                "build".to_string(),
                "x.bld".to_string(),
                "--backend=cranelift".to_string(),
                "--emit-rs=out.rs".to_string(),
            ],
            &mut out,
            &mut err,
        );
        assert_eq!(code, 2);
    }

    #[test]
    fn run_cranelift_without_main_emits_e6001() {
        let bld = temp_path("run_cl_no_main", "bld");
        let _cleanup = TempCleanup(vec![bld.clone()]);
        fs::write(
            &bld,
            "fn helper(x: i32) -> i32 uses(none) requires x >= 0 && x < 100 ensures result == x + 1 { return x + 1; }",
        )
        .unwrap();

        let mut out = Vec::new();
        let mut err = Vec::new();
        let code = run(
            &[
                "run".to_string(),
                bld.to_string_lossy().into_owned(),
                "--backend=cranelift".to_string(),
                "--format=json".to_string(),
            ],
            &mut out,
            &mut err,
        );
        assert_eq!(code, 1);
        let stderr = String::from_utf8(err).unwrap();
        assert!(stderr.contains("\"code\":\"E6001\""), "stderr: {stderr}");
    }

    struct TempDirCleanup(PathBuf);

    impl Drop for TempDirCleanup {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn temp_dir(label: &str) -> PathBuf {
        let dir =
            std::env::temp_dir().join(format!("blodus_cli_dir_{}_{}", std::process::id(), label));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn diamond_imports_deduplicate_without_e3002() {
        let dir = temp_dir("diamond");
        let _dir_guard = TempDirCleanup(dir.clone());

        fs::write(
            dir.join("common.bld"),
            "fn base(x: i64) -> i64 uses(none) requires x >= 0 && x <= 100 ensures result == x + 1 { return x + 1; }",
        )
        .unwrap();
        fs::write(
            dir.join("left.bld"),
            "import \"common.bld\";\nfn from_left(x: i64) -> i64 uses(none) requires x >= 0 && x <= 50 ensures result == x + 2 { return base(x) + 1; }",
        )
        .unwrap();
        fs::write(
            dir.join("right.bld"),
            "import \"./common.bld\";\nfn from_right(x: i64) -> i64 uses(none) requires x >= 0 && x <= 50 ensures result == x + 3 { return base(x) + 2; }",
        )
        .unwrap();
        let root = dir.join("main.bld");
        fs::write(
            &root,
            "import \"left.bld\";\nimport \"right.bld\";\nimport \"common.bld\";\nfn main() -> i64 uses(none) { return from_left(10) + from_right(10); }",
        )
        .unwrap();

        let mut out = Vec::new();
        let mut err = Vec::new();
        let code = run(
            &[
                "run".to_string(),
                root.to_string_lossy().into_owned(),
                "--backend=cranelift".to_string(),
            ],
            &mut out,
            &mut err,
        );
        assert_eq!(code, 0, "stderr: {}", String::from_utf8_lossy(&err));
        assert_eq!(String::from_utf8(out).unwrap(), "25\n");
    }

    #[test]
    fn import_cycle_is_detected_with_diagnostic() {
        let dir = temp_dir("cycle");
        let _dir_guard = TempDirCleanup(dir.clone());

        let a = dir.join("a.bld");
        let b = dir.join("b.bld");
        fs::write(
            &a,
            "import \"b.bld\";\nfn fa() -> i64 uses(none) { return 1; }",
        )
        .unwrap();
        fs::write(
            &b,
            "import \"a.bld\";\nfn fb() -> i64 uses(none) { return 2; }",
        )
        .unwrap();

        let mut out = Vec::new();
        let mut err = Vec::new();
        let code = run(
            &[
                "check".to_string(),
                a.to_string_lossy().into_owned(),
                "--format=json".to_string(),
            ],
            &mut out,
            &mut err,
        );
        assert_eq!(code, 1);
        let stderr = String::from_utf8(err).unwrap();
        assert!(stderr.contains("\"code\":\"E2002\""), "stderr: {stderr}");
        assert!(stderr.contains("Ciclo de importación"), "stderr: {stderr}");
    }

    #[test]
    fn slice_with_std_imports_accounts_for_all_sources_and_reduces_tokens() {
        let dir = temp_dir("slice_std");
        let _dir_guard = TempDirCleanup(dir.clone());
        let prog = dir.join("prog.bld");
        fs::write(
            &prog,
            r#"
import "std/math.bld";
import std::array;

fn target_fn(xs: read [i64]) -> i64
    uses(none)
    requires len(xs) <= 1000
    requires forall k in 0..len(xs) => xs[k] >= 0 && xs[k] <= 1000
{
    let s = array::sum(xs);
    return math::clamp(s, 0, 500);
}
"#,
        )
        .unwrap();

        let mut out = Vec::new();
        let mut err = Vec::new();
        let code = run(
            &[
                "slice".to_string(),
                prog.to_string_lossy().into_owned(),
                "target_fn".to_string(),
            ],
            &mut out,
            &mut err,
        );
        assert_eq!(code, 0, "stderr: {}", String::from_utf8_lossy(&err));
        let text = String::from_utf8(out).unwrap();
        assert!(text.contains("fn target_fn("), "text: {text}");
        assert!(text.contains("fn sum("), "text: {text}");
        assert!(text.contains("fn clamp("), "text: {text}");
        assert!(!text.contains("fn find_first("), "text: {text}");
        assert!(text.contains("reducción "), "text: {text}");

        // Extraer `tokens estimados: X / archivo completo: Y` y comprobar X < Y.
        let marker = "tokens estimados: ";
        let pos = text.find(marker).unwrap() + marker.len();
        let rest = &text[pos..];
        let (est_str, tail) = rest.split_once(" / archivo completo: ").unwrap();
        let (full_str, _) = tail.split_once(' ').unwrap();
        let est: usize = est_str.parse().unwrap();
        let full: usize = full_str.parse().unwrap();
        assert!(
            est < full,
            "expected slice tokens ({est}) < full tokens ({full})"
        );
    }

    #[test]
    fn run_cranelift_captures_stdout_in_text_and_json() {
        let dir = temp_dir("cl_stdout");
        let _dir_guard = TempDirCleanup(dir.clone());
        let prog = dir.join("io_prog.bld");
        fs::write(
            &prog,
            r#"
import "std/io.bld";

fn main() uses(io) {
    io::write_str("num=");
    io::write_line_int(42);
    io::write_line("done");
}
"#,
        )
        .unwrap();

        let mut out_text = Vec::new();
        let mut err_text = Vec::new();
        let code_text = run(
            &[
                "run".to_string(),
                prog.to_string_lossy().into_owned(),
                "--backend=cranelift".to_string(),
            ],
            &mut out_text,
            &mut err_text,
        );
        assert_eq!(
            code_text,
            0,
            "stderr: {}",
            String::from_utf8_lossy(&err_text)
        );
        assert_eq!(String::from_utf8(out_text).unwrap(), "num=42\ndone\n");

        let mut out_json = Vec::new();
        let mut err_json = Vec::new();
        let code_json = run(
            &[
                "run".to_string(),
                prog.to_string_lossy().into_owned(),
                "--backend=cranelift".to_string(),
                "--format=json".to_string(),
            ],
            &mut out_json,
            &mut err_json,
        );
        assert_eq!(
            code_json,
            0,
            "stderr: {}",
            String::from_utf8_lossy(&err_json)
        );
        let json = String::from_utf8(out_json).unwrap();
        assert!(json.contains("\"codegen\":\"cranelift\""), "json: {json}");
        assert!(
            json.contains("\"stdout\":\"num=42\\ndone\\n\""),
            "json: {json}"
        );
    }

    #[test]
    fn check_emits_e3005_e3008_and_e3009_in_text_and_json() {
        let e3005_bld = temp_path("diag_e3005", "bld");
        let e3008_bld = temp_path("diag_e3008", "bld");
        let e3009_bld = temp_path("diag_e3009", "bld");
        let _cleanup = TempCleanup(vec![
            e3005_bld.clone(),
            e3008_bld.clone(),
            e3009_bld.clone(),
        ]);

        // E3005: match no exhaustivo sobre Option
        fs::write(
            &e3005_bld,
            r#"
fn unwrap_missing(opt: Option<i64>) -> i64 uses(none) {
    return match opt {
        Some(v) => v,
    };
}
"#,
        )
        .unwrap();

        // E3008: escape de referencia de arena local dentro de Some(...) / ?
        fs::write(
            &e3008_bld,
            r#"
fn escape_in_some() -> Option<str> uses(alloc) {
    arena a {
        let s = arena_clone_str(a, "local");
        return Some(s);
    }
}
"#,
        )
        .unwrap();

        // E3009: operador '?' con tipo de error incompatible
        fs::write(
            &e3009_bld,
            r#"
fn bad_try(res: Result<i64, str>) -> Result<i64, i64> uses(none) {
    let v = res?;
    return Ok(v);
}
"#,
        )
        .unwrap();

        for (path, expected_code) in [
            (&e3005_bld, "E3005"),
            (&e3008_bld, "E3008"),
            (&e3009_bld, "E3009"),
        ] {
            let mut out_text = Vec::new();
            let mut err_text = Vec::new();
            let code_text = run(
                &[
                    "check".to_string(),
                    path.to_string_lossy().into_owned(),
                    "--format=text".to_string(),
                ],
                &mut out_text,
                &mut err_text,
            );
            assert_eq!(code_text, 1);
            let text_err = String::from_utf8(err_text).unwrap();
            assert!(
                text_err.contains(&format!("{expected_code}: ")),
                "expected text {expected_code}, got: {text_err}"
            );

            let mut out_json = Vec::new();
            let mut err_json = Vec::new();
            let code_json = run(
                &[
                    "check".to_string(),
                    path.to_string_lossy().into_owned(),
                    "--format=json".to_string(),
                ],
                &mut out_json,
                &mut err_json,
            );
            assert_eq!(code_json, 1);
            let json_err = String::from_utf8(err_json).unwrap();
            assert!(
                json_err.contains(&format!("\"code\":\"{expected_code}\"")),
                "expected json {expected_code}, got: {json_err}"
            );
        }
    }
}
