use std::fs;
use std::path::PathBuf;
use std::process::Command;

use blodus_hir::{lower_and_check, HirModule};
use blodus_parser::parse;
use blodus_smg::SemanticGraph;
use blodus_verifier::Verifier;

use crate::{
    compile_rust_source, generate_rust, generate_rust_with_options, CodegenError, CodegenOptions,
    CrateType, CRATE_NAME,
};

struct TempArtifact(PathBuf);

impl TempArtifact {
    fn new(label: &str, ext: &str) -> Self {
        let path = std::env::temp_dir().join(format!(
            "blodus_codegen_test_{}_{label}{ext}",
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

fn compile_and_run(rust_src: &str, label: &str) -> String {
    let bin = TempArtifact::new(label, std::env::consts::EXE_SUFFIX);
    compile_rust_source(rust_src, bin.path(), CrateType::Bin)
        .unwrap_or_else(|e| panic!("falló rustc para {label}:\n{e}\n--- fuente ---\n{rust_src}"));

    let output = Command::new(bin.path())
        .output()
        .unwrap_or_else(|e| panic!("no se pudo ejecutar '{}': {e}", bin.path().display()));
    assert!(
        output.status.success(),
        "binario {label} terminó con error: {}\nstderr: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8_lossy(&output.stdout).trim().to_string()
}

#[test]
fn identifies_crate() {
    assert_eq!(CRATE_NAME, "blodus-codegen-rust");
}

#[test]
fn deterministic_emission() {
    let src = r#"
        component Posicion { x: f32, y: f32 }
        hot_module defensa {
            fn clasificar(x: i32) -> Estado
                uses(none)
                requires x >= 0
                ensures x > 10 ==> result == Estado::Alto
            {
                if x > 10 {
                    return Estado::Alto;
                }
                return Estado::Bajo;
            }
        }
    "#;
    let hir = build_hir("det.bld", src);
    let first = generate_rust(&hir).expect("primera generación");
    let second = generate_rust(&hir).expect("segunda generación");
    assert_eq!(first, second, "la salida debe ser idéntica byte a byte");
    assert!(first.contains("pub enum Estado"), "enum implícito faltante");
}

#[test]
fn arithmetic_let_mut_compound_assign_and_if_else_executes() {
    let src = r#"
        fn calcular(n: i32) -> i32
            uses(none)
        {
            let mut acc: i32 = 1;
            acc += n * 2;
            acc -= 3;
            acc *= 2;
            if acc > 10 {
                acc = acc + 5;
            } else {
                acc = acc - 1;
            }
            return acc;
        }
    "#;
    let hir = build_hir("arith.bld", src);
    let opts = CodegenOptions {
        include_proof_comments: true,
        main_body: Some(r#"println!("{},{}", calcular(5), calcular(2));"#.to_string()),
    };
    let rust_src = generate_rust_with_options(&hir, &opts).expect("generación");
    let stdout = compile_and_run(&rust_src, "arith_bin");
    // n=5: 1 + 10 = 11, -3 = 8, *2 = 16 (>10) => 21
    // n=2: 1 + 4 = 5, -3 = 2, *2 = 4 (<=10) => 3
    assert_eq!(stdout, "21,3");
}

#[test]
fn rfc_example_b_full_pipeline_verified_and_executed() {
    let src = r#"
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
    "#;
    let hir = build_hir("rfc_b.bld", src);

    let mut smg = SemanticGraph::in_memory();
    let verifier = Verifier::with_auto_backend();
    let report = verifier.verify_module(&hir, &mut smg);
    assert!(
        report.is_ok(),
        "RFC Ejemplo B debe verificarse: {:?}",
        report.diagnostics
    );

    let opts = CodegenOptions {
        include_proof_comments: true,
        main_body: Some(
            r#"let p_mal = filtro_trafico::Paquete { origen_ip: 1, entropia: 7.9, tamanio: 512 };
let p_ok = filtro_trafico::Paquete { origen_ip: 2, entropia: 4.0, tamanio: 256 };
println!("{:?}|{:?}", filtro_trafico::evaluar_amenaza(&p_mal, 12000), filtro_trafico::evaluar_amenaza(&p_ok, 100));"#
                .to_string(),
        ),
    };
    let rust_src = generate_rust_with_options(&hir, &opts).expect("generación");
    let stdout = compile_and_run(&rust_src, "rfc_b_bin");
    assert_eq!(stdout, "Aislar|Permitir");
}

#[test]
fn structs_refined_alias_and_proof_erasure_lib() {
    let src = r#"
        type Porcentaje = u8 where self <= 100;

        type Perfil = struct {
            nombre: String,
            nivel: Porcentaje
        };

        fn nivel_seguro(p: read Perfil) -> Porcentaje
            uses(none)
            requires p.nivel <= 100
            ensures result <= 100
        {
            return p.nivel;
        }
    "#;
    let hir = build_hir("proof_erasure.bld", src);

    let with_comments = generate_rust(&hir).expect("con comentarios");
    assert!(with_comments.contains("/// where self <= 100"));
    assert!(with_comments.contains("/// requires p.nivel <= 100"));
    assert!(with_comments.contains("/// ensures result <= 100"));
    assert!(with_comments.contains("pub type Porcentaje = u8;"));
    assert!(
        !with_comments.contains("Clone, Copy, PartialEq)]\npub struct Perfil"),
        "Perfil contiene String y no debe derivar Copy:\n{with_comments}"
    );

    let lib = TempArtifact::new("proof_erasure_lib", ".rlib");
    compile_rust_source(&with_comments, lib.path(), CrateType::Lib)
        .unwrap_or_else(|e| panic!("rustc falló:\n{e}\n{with_comments}"));

    let without_comments = generate_rust_with_options(
        &hir,
        &CodegenOptions {
            include_proof_comments: false,
            main_body: None,
        },
    )
    .expect("sin comentarios");
    assert!(!without_comments.contains("///"));
}

#[test]
fn modular_calls_read_param_and_math_builtins() {
    let src = r#"
        type Punto = struct {
            x: f32,
            y: f32
        };

        fn norma_l1(p: read Punto) -> f32
            uses(none)
        {
            return abs(p.x) + abs(p.y);
        }

        fn puntuar(p: Punto, limite: f32) -> f32
            uses(none)
        {
            let n: f32 = norma_l1(p);
            return max(0.0, min(n, limite));
        }
    "#;
    let hir = build_hir("modular.bld", src);
    let opts = CodegenOptions {
        include_proof_comments: true,
        main_body: Some(
            r#"let a = Punto { x: -3.0, y: 4.0 };
let b = Punto { x: -10.0, y: 5.0 };
println!("{}|{}", puntuar(a, 10.0), puntuar(b, 8.0));"#
                .to_string(),
        ),
    };
    let rust_src = generate_rust_with_options(&hir, &opts).expect("generación");
    assert!(
        rust_src.contains("norma_l1(&p)"),
        "auto-borrow faltante:\n{rust_src}"
    );
    assert!(rust_src.contains("fn __blodus_max"));
    assert!(rust_src.contains("fn __blodus_min"));

    let stdout = compile_and_run(&rust_src, "modular_bin");
    assert_eq!(stdout, "7|8");
}

#[test]
fn rfc_example_a_ecs_system_compiles_as_lib() {
    let src = r#"
        component Posicion { x: f32, y: f32 }
        component Velocidad { vx: f32, vy: f32 }
        component Energia { valor: f32 where self >= 0.0 }

        system actualizar_unidades(
            dt: f32 where dt > 0.0 && dt <= 1.0,
            query: [write Posicion, read Velocidad, write Energia]
        )
            uses(none)
            ensures forall u in query => u.Energia.valor >= 0.0
        {
            parallel for u in query {
                if u.Energia.valor > 0.0 {
                    u.Posicion.x += u.Velocidad.vx * dt;
                    u.Posicion.y += u.Velocidad.vy * dt;
                    u.Energia.valor = max(0.0, u.Energia.valor - (0.1 * dt));
                }
            }
        }
    "#;
    let hir = build_hir("rfc_a.bld", src);
    let rust_src = generate_rust(&hir).expect("generación RFC A");
    assert!(rust_src.contains("for __blodus_idx in 0..__blodus_len"));
    assert!(rust_src.contains("posicion[__blodus_idx].x"));
    assert!(rust_src.contains("velocidad[__blodus_idx].vx"));
    assert!(rust_src.contains("energia[__blodus_idx].valor"));

    let lib = TempArtifact::new("rfc_a_lib", ".rlib");
    compile_rust_source(&rust_src, lib.path(), CrateType::Lib)
        .unwrap_or_else(|e| panic!("rustc falló para RFC A:\n{e}\n{rust_src}"));
}

#[test]
fn compile_failure_surfaces_e6002_json_diagnostic() {
    let bad_rust = "pub fn roto() -> i32 { \"no soy entero\" }\n";
    let lib = TempArtifact::new("bad_lib", ".rlib");
    let err = compile_rust_source(bad_rust, lib.path(), CrateType::Lib)
        .expect_err("debe fallar la compilación");
    assert!(
        matches!(err, CodegenError::CompileFailed(_)),
        "err: {err:?}"
    );

    let diag = err.to_diagnostic("bad.bld");
    assert_eq!(diag.code, "E6002");
    let json = diag.to_json();
    assert!(json.contains("\"phase\":\"codegen\""), "json: {json}");
    assert!(json.contains("\"code\":\"E6002\""), "json: {json}");
    assert!(json.contains("\"status\":\"error\""), "json: {json}");
}
