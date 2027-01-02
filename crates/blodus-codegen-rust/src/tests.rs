use std::fs;
use std::path::PathBuf;
use std::process::Command;

use blodus_hir::{lower_and_check, HirModule, NodeId};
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

#[test]
fn while_and_for_loops_with_proof_erasure_compile_and_execute() {
    let src = r#"
        fn sum_while(n: i64) -> i64
            uses(none)
            requires n >= 0 && n <= 1000
            ensures result >= 0
        {
            let mut i = 0;
            let mut acc = 0;
            while i < n
                invariant 0 <= i && i <= n
                invariant acc >= 0 && acc <= i * 1000
                decreases n - i
            {
                acc += i;
                i += 1;
            }
            return acc;
        }

        fn sum_for(n: i64) -> i64
            uses(none)
            requires n >= 0 && n <= 1000
            ensures result >= 0
        {
            let mut acc: i64 = 0;
            for i in 0..n
                invariant acc >= 0 && acc <= i * 1000
                decreases n - i
            {
                acc += i;
            }
            return acc;
        }
    "#;
    let hir = build_hir("loops.bld", src);

    let mut smg = SemanticGraph::in_memory();
    let report = Verifier::with_auto_backend().verify_module(&hir, &mut smg);
    assert!(
        report.is_ok(),
        "falló verificación: {:?}",
        report.diagnostics
    );

    let neg_src = r#"
        fn sum_neg_range() -> i64
            uses(none)
        {
            let mut acc: i64 = 0;
            for i in -2..3 {
                acc += i;
            }
            return acc;
        }
    "#;
    let neg_hir = build_hir("neg_loop.bld", neg_src);

    let with_comments = generate_rust_with_options(
        &hir,
        &CodegenOptions {
            include_proof_comments: true,
            main_body: Some(r#"println!("{}|{}", sum_while(6), sum_for(6));"#.to_string()),
        },
    )
    .expect("generación con comentarios");
    assert!(with_comments.contains("/// invariant: 0 <= i && i <= n"));
    assert!(with_comments.contains("/// decreases: n - i"));
    assert!(with_comments.contains("/// invariant: acc >= 0 && acc <= i * 1000"));
    assert!(with_comments.contains("while i < n {"));
    assert!(with_comments.contains("for i in (0)..(n) {"));

    let stdout = compile_and_run(&with_comments, "loops_bin");
    assert_eq!(stdout, "15|15");

    let neg_rust = generate_rust_with_options(
        &neg_hir,
        &CodegenOptions {
            include_proof_comments: false,
            main_body: Some(r#"println!("{}", sum_neg_range());"#.to_string()),
        },
    )
    .expect("generación neg_loop");
    let neg_stdout = compile_and_run(&neg_rust, "neg_loops_bin");
    assert_eq!(neg_stdout, "0");

    let without_comments = generate_rust_with_options(
        &hir,
        &CodegenOptions {
            include_proof_comments: false,
            main_body: None,
        },
    )
    .expect("generación sin comentarios");
    assert!(!without_comments.contains("///"));
}

#[test]
fn slices_array_literals_indexing_len_and_quantifier_erasure_execute() {
    let src = r#"
        fn sum_slice(arr: read [i64]) -> i64
            uses(none)
            requires len(arr) <= 1000
            requires forall k in 0..len(arr) => arr[k] >= 0 && arr[k] <= 1000
            ensures result >= 0
        {
            let mut acc = 0;
            for i in 0..len(arr)
                invariant acc >= 0 && acc <= i * 1000
            {
                acc += arr[i];
            }
            return acc;
        }

        fn find_first(arr: [i64], target: i64) -> i64
            uses(none)
            ensures result == -1 || (0 <= result && result < len(arr) && arr[result] == target)
            ensures result == -1 ==> forall k in 0..len(arr) => arr[k] != target
        {
            let mut i = 0;
            while i < len(arr)
                invariant 0 <= i && i <= len(arr)
                invariant forall k in 0..i => arr[k] != target
                decreases len(arr) - i
            {
                if arr[i] == target {
                    return i;
                }
                i += 1;
            }
            return -1;
        }

        fn contains(arr: read [i64], target: i64) -> bool
            uses(none)
            ensures result == (exists k in 0..len(arr) => arr[k] == target)
        {
            for i in 0..len(arr)
                invariant forall k in 0..i => arr[k] != target
            {
                if arr[i] == target {
                    return true;
                }
            }
            return false;
        }

        fn fill_and_bump(arr: write [i64], v: i64)
            uses(none)
            requires len(arr) >= 2 && v >= -1000 && v <= 1000
        {
            for i in 0..arr.len() {
                arr[i] = v;
            }
            arr[1] += 10;
        }

        fn exercise_slices() -> i64
            uses(none)
        {
            let raw = [10, 20, 30];
            let s_ro: [i64] = [1, 2, 3, 4];
            let s_read: read [i64] = s_ro;
            let mut mut_raw = [0, 0, 0];
            let mut s_wr: write [i64] = [5, 5];

            let a = sum_slice(raw);
            let b = sum_slice(s_ro);
            let c = find_first(s_read, 3);
            let mut d = 0;
            if contains(raw, 20) {
                d = 1;
            }
            fill_and_bump(mut_raw, 4);
            fill_and_bump(s_wr, 7);
            let e = sum_slice(s_wr);
            return a + b + c + d + mut_raw[1] + e;
        }
    "#;
    let hir = build_hir("slices.bld", src);

    let verifier = Verifier::with_auto_backend();
    for fn_name in ["sum_slice", "find_first", "contains", "fill_and_bump"] {
        let (status, _, diags) = verifier.verify_function(&hir, &NodeId::from(fn_name));
        assert_eq!(
            status,
            blodus_verifier::NodeStatus::Verified,
            "falló verificación de {fn_name}: {diags:?}"
        );
    }

    let rust_src = generate_rust_with_options(
        &hir,
        &CodegenOptions {
            include_proof_comments: true,
            main_body: Some(r#"println!("{}", exercise_slices());"#.to_string()),
        },
    )
    .expect("generación de slices");

    assert!(rust_src.contains("/// invariant: forall k in 0..i => arr[k] != target"));
    assert!(rust_src.contains("/// ensures result == exists k in 0..len(arr) => arr[k] == target"));
    assert!(rust_src.contains("let s_ro: &[i64] = &[1, 2, 3, 4];"));
    assert!(rust_src.contains("let mut s_wr: &mut [i64] = &mut [5, 5];"));
    assert!(rust_src.contains("sum_slice(&raw)"));
    assert!(rust_src.contains("sum_slice(s_ro)"));
    assert!(rust_src.contains("sum_slice(&*s_wr)"));
    assert!(rust_src.contains("fill_and_bump(&mut mut_raw, 4)"));
    assert!(rust_src.contains("fill_and_bump(s_wr, 7)"));
    assert!(rust_src.contains("(arr.len() as i64)"));

    let stdout = compile_and_run(&rust_src, "slices_bin");
    // a=60, b=10, c=2, d=1, mut_raw[1]=14, e=(7+17)=24 -> 60+10+2+1+14+24 = 111
    assert_eq!(stdout, "111");
}

#[test]
fn strings_io_builtins_and_std_like_hot_modules_execute() {
    let src = r#"
        hot_module math {
            fn abs(x: i64) -> i64
                uses(none)
            {
                if x < 0 {
                    return -x;
                }
                return x;
            }

            fn clamp(x: i64, lo: i64, hi: i64) -> i64
                uses(none)
            {
                if x < lo {
                    return lo;
                }
                if x > hi {
                    return hi;
                }
                return x;
            }
        }

        hot_module array {
            fn sum(arr: read [i64]) -> i64
                uses(none)
            {
                let mut acc: i64 = 0;
                for i in 0..len(arr) {
                    acc += arr[i];
                }
                return acc;
            }
        }

        hot_module io {
            fn write_line(s: str)
                uses(io)
            {
                println(s);
            }

            fn write_tagged(tag: read str, val: i64)
                uses(io)
            {
                print_str(tag);
                print_str(":");
                println_int(val);
            }
        }

        fn greeting() -> str
            uses(none)
        {
            return "hello \"blodus\"\\n";
        }

        fn main()
            uses(io)
        {
            let msg: str = greeting();
            io::write_line(msg);
            let vals = [1, 2, 3, 4];
            let s = array::sum(vals);
            let a = math::abs(-12);
            let c = math::clamp(a, 0, 10);
            io::write_tagged("sum", s);
            print_int(c);
            println();
        }
    "#;
    let hir = build_hir("std_io.bld", src);
    let rust_src = generate_rust(&hir).expect("generación std/io");
    assert!(!rust_src.contains("pub mod std"));
    assert!(rust_src.contains("pub mod math"));
    assert!(rust_src.contains("pub mod array"));
    assert!(rust_src.contains("pub mod io"));
    assert!(rust_src.contains("pub fn greeting() -> &'static str"));
    assert!(rust_src.contains("pub fn write_line(s: &str)"));
    assert!(rust_src.contains("pub fn write_tagged(tag: &str, val: i64)"));

    let stdout = compile_and_run(&rust_src, "std_io_bin");
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(lines, vec!["hello \"blodus\"\\n", "sum:10", "10"]);
}

#[test]
fn block_scoping_does_not_leak_slice_var_tracking_across_if_branches() {
    let src = r#"
        fn sum_read(arr: read [i64]) -> i64
            uses(none)
        {
            let mut acc: i64 = 0;
            for i in 0..len(arr) {
                acc += arr[i];
            }
            return acc;
        }

        fn branch_shadow(flag: bool) -> i64
            uses(none)
        {
            if flag {
                let x: [i64] = [1, 2];
                return sum_read(x);
            } else {
                let x = [3, 4];
                return sum_read(x);
            }
        }
    "#;
    let hir = build_hir("scope_shadow.bld", src);
    let rust_src = generate_rust_with_options(
        &hir,
        &CodegenOptions {
            include_proof_comments: false,
            main_body: Some(
                r#"println!("{}|{}", branch_shadow(true), branch_shadow(false));"#.to_string(),
            ),
        },
    )
    .expect("generación");
    let stdout = compile_and_run(&rust_src, "scope_shadow_bin");
    assert_eq!(stdout, "3|7");
}

#[test]
fn large_i64_literals_in_print_int_and_println_int_execute() {
    let src = r#"
        fn main()
            uses(io)
        {
            print_int(1234567890123);
            print_str("|");
            println_int(-9876543210);
        }
    "#;
    let hir = build_hir("large_ints.bld", src);
    let rust_src = generate_rust(&hir).expect("generación");
    let stdout = compile_and_run(&rust_src, "large_ints_bin");
    assert_eq!(stdout, "1234567890123|-9876543210");
}

#[test]
fn let_mut_slice_without_explicit_write_supports_mutation_and_write_read_calls() {
    let src = r#"
        fn add_at(arr: write [i64], idx: i64, delta: i64)
            uses(none)
            requires 0 <= idx && idx < len(arr)
        {
            arr[idx] += delta;
        }

        fn sum_read(arr: read [i64]) -> i64
            uses(none)
        {
            let mut acc: i64 = 0;
            for i in 0..len(arr) {
                acc += arr[i];
            }
            return acc;
        }

        fn main()
            uses(io)
        {
            let mut arr: [i64] = [10, 20, 30, 40];
            arr[0] = 15;
            add_at(arr, 2, 5);
            println_int(sum_read(arr));
        }
    "#;
    let hir = build_hir("mut_slice_local.bld", src);
    let rust_src = generate_rust(&hir).expect("generación");
    assert!(
        rust_src.contains("let mut arr: &mut [i64] = &mut [10, 20, 30, 40];"),
        "rust_src:\n{rust_src}"
    );
    assert!(
        rust_src.contains("add_at(arr, 2, 5)"),
        "rust_src:\n{rust_src}"
    );
    assert!(
        rust_src.contains("sum_read(&*arr)"),
        "rust_src:\n{rust_src}"
    );
    let stdout = compile_and_run(&rust_src, "mut_slice_local_bin");
    // 15 + 20 + 35 + 40 = 110
    assert_eq!(stdout, "110");
}

#[test]
fn structs_nested_chained_field_reads_writes_and_auto_borrowing_execute() {
    let src = r#"
        struct Inner {
            c: i64,
            flag: bool,
        }

        struct Outer {
            b: Inner,
            tag: i64,
        }

        fn read_sum(o: read Outer) -> i64
            uses(none)
        {
            if o.b.flag {
                return o.b.c + o.tag;
            }
            return o.tag;
        }

        fn bump_inner(o: write Outer, delta: i64)
            uses(none)
        {
            o.b.c = o.b.c + delta;
        }

        fn take_by_val(o: Outer) -> i64
            uses(none)
        {
            return o.b.c;
        }

        fn forward_write(o: write Outer) -> i64
            uses(none)
        {
            bump_inner(o, 10);
            let r = read_sum(o);
            let v = take_by_val(o);
            return r + v;
        }

        fn main()
            uses(io)
        {
            let mut a = Outer { b: Inner { c: 5, flag: true }, tag: 2 };
            a.b.c = 20;
            let res = forward_write(a);
            println_int(a.b.c);
            print_str("|");
            println_int(res);
        }
    "#;
    let hir = build_hir("nested_structs.bld", src);
    let rust_src = generate_rust(&hir).expect("generación nested_structs");
    assert!(
        rust_src.contains("#[derive(Debug, Clone, Copy, PartialEq)]\npub struct Inner {\n"),
        "Inner debe derivar Copy sin lifetime:\n{rust_src}"
    );
    assert!(
        rust_src.contains("#[derive(Debug, Clone, Copy, PartialEq)]\npub struct Outer {\n"),
        "Outer debe derivar Copy sin lifetime:\n{rust_src}"
    );
    assert!(rust_src.contains("o: &Outer"), "read param:\n{rust_src}");
    assert!(
        rust_src.contains("o: &mut Outer"),
        "write param:\n{rust_src}"
    );
    assert!(
        rust_src.contains("read_sum(&*o)"),
        "auto-reborrow read desde write:\n{rust_src}"
    );
    assert!(
        rust_src.contains("take_by_val(*o)"),
        "deref para param por valor:\n{rust_src}"
    );
    let stdout = compile_and_run(&rust_src, "nested_structs_bin");
    // a.b.c = 20 -> +10 = 30; r = 30 + 2 = 32; v = 30; res = 62
    assert_eq!(stdout, "30\n|62");
}

#[test]
fn structs_and_enums_derive_copy_with_refs_and_omit_copy_for_string() {
    let src = r#"
        struct SliceBox {
            label: str,
            items: [i64],
        }

        struct Wrapper {
            inner: SliceBox,
            weight: i64,
        }

        struct OwnedProfile {
            name: String,
            score: i64,
        }

        enum Packet {
            Empty,
            Text(str),
            Batch([i64]),
            Wrapped(Wrapper),
        }

        enum OwnedMsg {
            None,
            Owned(String),
        }

        fn sum_slice(xs: read [i64]) -> i64
            uses(none)
        {
            let mut acc: i64 = 0;
            for i in 0..len(xs) {
                acc += xs[i];
            }
            return acc;
        }

        fn make_box(xs: read [i64]) -> SliceBox
            uses(none)
        {
            return SliceBox { label: "ok", items: xs };
        }

        fn static_packet() -> Packet
            uses(none)
        {
            return Packet::Text("blodus");
        }

        fn inspect_packet(p: read Packet) -> i64
            uses(none)
        {
            return match p {
                Packet::Empty => 0,
                Packet::Text(s) => len(s),
                Packet::Batch(xs) => sum_slice(xs),
                Packet::Wrapped(w) => {
                    let sub = w.inner.items;
                    return sum_slice(sub) + w.weight;
                }
            };
        }

        fn main()
            uses(io)
        {
            let b = make_box([1, 2, 3]);
            let b_items = b.items;
            let p1 = Packet::Batch([4, 5, 6]);
            let p2 = static_packet();
            let p3 = Packet::Wrapped(Wrapper { inner: b, weight: 10 });
            let total = sum_slice(b_items)
                + sum_slice(b.items)
                + inspect_packet(p1)
                + inspect_packet(p2)
                + inspect_packet(p3);
            println_int(total);
        }
    "#;
    let hir = build_hir("refs_copy.bld", src);
    let rust_src = generate_rust(&hir).expect("generación refs_copy");

    assert!(
        rust_src.contains("#[derive(Debug, Clone, Copy, PartialEq)]\npub struct SliceBox<'a>"),
        "SliceBox debe derivar Copy y tener <'a>:\n{rust_src}"
    );
    assert!(
        rust_src.contains("pub label: &'a str,"),
        "label debe ser &'a str:\n{rust_src}"
    );
    assert!(
        rust_src.contains("pub items: &'a [i64],"),
        "items debe ser &'a [i64]:\n{rust_src}"
    );
    assert!(
        rust_src.contains("#[derive(Debug, Clone, Copy, PartialEq)]\npub struct Wrapper<'a>"),
        "Wrapper debe derivar Copy y tener <'a>:\n{rust_src}"
    );
    assert!(
        rust_src.contains("pub inner: SliceBox<'a>,"),
        "inner debe ser SliceBox<'a>:\n{rust_src}"
    );
    assert!(
        rust_src.contains("#[derive(Debug, Clone, PartialEq)]\npub struct OwnedProfile {"),
        "OwnedProfile contiene String y no debe derivar Copy ni <'a>:\n{rust_src}"
    );
    assert!(
        rust_src.contains("#[derive(Debug, Clone, Copy, PartialEq)]\npub enum Packet<'a>"),
        "Packet debe derivar Copy y tener <'a>:\n{rust_src}"
    );
    assert!(
        rust_src.contains("#[derive(Debug, Clone, PartialEq)]\npub enum OwnedMsg {"),
        "OwnedMsg contiene String y no debe derivar Copy ni <'a>:\n{rust_src}"
    );
    assert!(
        rust_src.contains("pub fn make_box<'a>(xs: &'a [i64]) -> SliceBox<'a>"),
        "make_box debe ligar xs con SliceBox<'a>:\n{rust_src}"
    );
    assert!(
        rust_src.contains("pub fn static_packet() -> Packet<'static>"),
        "0 ref params retornando Packet debe usar 'static:\n{rust_src}"
    );
    assert!(
        rust_src.contains("sum_slice(b_items)"),
        "Scope debe trackear slice_vars tras FieldAccess:\n{rust_src}"
    );
    assert!(
        rust_src.contains("sum_slice(b.items)"),
        "FieldAccess de tipo slice no debe doble-prestar:\n{rust_src}"
    );
    assert!(
        rust_src.contains("sum_slice(xs)"),
        "Scope debe trackear bindings slice en match:\n{rust_src}"
    );
    assert!(
        !rust_src.contains("pub enum Packet {"),
        "enum declarado no debe emitirse duplicado como implicit_enum:\n{rust_src}"
    );

    let stdout = compile_and_run(&rust_src, "refs_copy_bin");
    // b_items=6 + b.items=6 + p1=15 + p2=6 + p3=(6+10)=16 -> 49
    assert_eq!(stdout, "49");
}

#[test]
fn enum_match_expr_and_stmt_with_bool_int_wildcard_and_destructuring_execute() {
    let src = r#"
        enum Mode {
            Fast,
            Safe,
        }

        enum Event {
            Ping,
            Value(i64),
            Pair(i64, i64),
        }

        fn score_bool(b: bool) -> i64
            uses(none)
        {
            return match b {
                true => 10,
                false => 20,
            };
        }

        fn score_int(n: i64) -> i64
            uses(none)
        {
            return match n {
                0 => 100,
                -1 => 200,
                _ => n * 3,
            };
        }

        fn eval_event(ev: Event) -> i64
            uses(none)
        {
            let v = match ev {
                Event::Ping => 1,
                Event::Value(x) => x,
                Event::Pair(a, b) => a + b,
            };
            return v;
        }

        fn accumulate_stmt(ev: read Event, total: write OuterAcc, flag: bool)
            uses(none)
        {
            match ev {
                Event::Ping => {
                    total.sum += 1;
                }
                Event::Value(v) => {
                    total.sum += v;
                }
                Event::Pair(a, _) => {
                    total.sum += a;
                }
            }
            match flag {
                true => 1,
                false => 2,
            }
        }

        struct OuterAcc {
            sum: i64,
        }

        fn main()
            uses(io)
        {
            let m1 = Mode::Fast;
            let m2 = Mode::Fast;
            let mut eq_bonus: i64 = 0;
            if m1 == m2 {
                eq_bonus = 5;
            }
            let mut acc = OuterAcc { sum: 0 };
            accumulate_stmt(Event::Ping, acc, true);
            accumulate_stmt(Event::Value(7), acc, false);
            accumulate_stmt(Event::Pair(11, 99), acc, true);

            let out = eq_bonus
                + acc.sum
                + score_bool(true)
                + score_bool(false)
                + score_int(0)
                + score_int(-1)
                + score_int(4)
                + eval_event(Event::Pair(2, 3));
            println_int(out);
        }
    "#;
    let hir = build_hir("match_all.bld", src);
    let rust_src = generate_rust(&hir).expect("generación match_all");

    // Verificar que los enums declarados NO aparecen en implicit_enums.
    assert_eq!(rust_src.matches("pub enum Mode").count(), 1);
    assert_eq!(rust_src.matches("pub enum Event").count(), 1);
    assert!(rust_src.contains("Event::Pair(a, _) => {"));

    let stdout = compile_and_run(&rust_src, "match_all_bin");
    // eq_bonus=5, acc.sum=(1+7+11)=19, bool=10+20=30, int=100+200+12=312, eval_event=5
    // total = 5 + 19 + 30 + 312 + 5 = 371
    assert_eq!(stdout, "371");
}

#[test]
fn hot_module_scoped_struct_enum_and_match_with_diverging_arm_execute() {
    let src = r#"
        hot_module net {
            struct Header {
                code: i64,
                label: str,
            }

            enum Msg {
                Drop,
                Data(Header, [i64]),
            }

            fn handle(m: Msg) -> i64
                uses(none)
            {
                let base = match m {
                    net::Msg::Drop => {
                        return -1;
                    }
                    net::Msg::Data(hdr, payload) => hdr.code + len(payload),
                };
                return base * 2;
            }
        }

        fn main()
            uses(io)
        {
            let h = net::Header { code: 10, label: "ok" };
            let r1 = net::handle(net::Msg::Drop);
            let r2 = net::handle(net::Msg::Data(h, [1, 2, 3]));
            println_int(r1 + r2);
        }
    "#;
    let hir = build_hir("hot_mod_match.bld", src);
    let rust_src = generate_rust(&hir).expect("generación hot_mod_match");
    assert!(rust_src.contains("pub mod net {"));
    assert_eq!(rust_src.matches("pub enum Msg").count(), 1);
    assert_eq!(rust_src.matches("pub struct Header").count(), 1);
    let stdout = compile_and_run(&rust_src, "hot_mod_match_bin");
    // r1 = -1, r2 = (10 + 3) * 2 = 26 -> 25
    assert_eq!(stdout, "25");
}

fn assert_rustc_zero_warnings_and_run(rust_src: &str, label: &str) -> String {
    let rs_file = TempArtifact::new(label, ".rs");
    let bin = TempArtifact::new(label, std::env::consts::EXE_SUFFIX);
    fs::write(rs_file.path(), rust_src).expect("write rs temp");
    let compile = Command::new("rustc")
        .arg("--edition")
        .arg("2021")
        .arg("-D")
        .arg("warnings")
        .arg("--crate-type")
        .arg("bin")
        .arg("-o")
        .arg(bin.path())
        .arg(rs_file.path())
        .output()
        .expect("run rustc");
    assert!(
        compile.status.success(),
        "rustc -D warnings falló para {label}:\nstderr: {}\n--- fuente ---\n{rust_src}",
        String::from_utf8_lossy(&compile.stderr)
    );
    let output = Command::new(bin.path())
        .output()
        .expect("execute compiled binary");
    assert!(
        output.status.success(),
        "binario {label} terminó con error: {}\nstderr: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8_lossy(&output.stdout).trim().to_string()
}

fn assert_rustc_zero_warnings_lib(rust_src: &str, label: &str) {
    let rs_file = TempArtifact::new(label, ".rs");
    let lib = TempArtifact::new(label, ".rlib");
    fs::write(rs_file.path(), rust_src).expect("write rs lib temp");
    let compile = Command::new("rustc")
        .arg("--edition")
        .arg("2021")
        .arg("-D")
        .arg("warnings")
        .arg("--crate-type")
        .arg("lib")
        .arg("-o")
        .arg(lib.path())
        .arg(rs_file.path())
        .output()
        .expect("run rustc lib");
    assert!(
        compile.status.success(),
        "rustc -D warnings (lib) falló para {label}:\nstderr: {}\n--- fuente ---\n{rust_src}",
        String::from_utf8_lossy(&compile.stderr)
    );
}

#[test]
fn non_arena_code_omits_blodus_arena_struct() {
    let src = r#"
        struct Point { x: i64, y: i64 }
        fn add_pts(p: read Point) -> i64 uses(none) {
            return p.x + p.y;
        }
    "#;
    let hir = build_hir("no_arena.bld", src);
    let rust_src = generate_rust(&hir).expect("generación");
    assert!(!rust_src.contains("BlodusArena"));
    assert!(!rust_src.contains("BlodusArenaState"));
}

#[test]
fn arena_blocks_alloc_array_clone_concat_and_zero_warnings_execute() {
    let src = r#"
        fn bump_write(xs: write [i64]) uses(none) {
            xs[0] += 5;
        }

        fn sum_read(xs: read [i64]) -> i64 uses(none) {
            let mut acc: i64 = 0;
            for i in 0..len(xs) {
                acc += xs[i];
            }
            return acc;
        }

        fn main() uses(io, alloc) {
            arena a {
                let empty = arena_alloc_array(a, 0, 7);
                let ro = arena_alloc_array(a, 3, 10);
                let mut rw = arena_alloc_array(a, 3, 1);
                rw[1] = 20;
                bump_write(rw);

                let s1 = arena_clone_str(a, "blo");
                let s2 = arena_concat_str(a, s1, "dus");
                let s_empty = arena_clone_str(a, "");
                let s3 = arena_concat_str(a, s2, s_empty);
                println(s3);

                let total = len(empty) + sum_read(ro) + sum_read(rw);
                println_int(total);
            }

            arena small(16) {
                let c1 = arena_alloc_array(small, 4, 2);
                let c2 = arena_alloc_array(small, 4, 3);
                let s = arena_concat_str(small, "chunk_", "growth");
                println(s);
                println_int(sum_read(c1) + sum_read(c2));
            }
        }
    "#;
    let hir = build_hir("arena_basics.bld", src);
    let rust_src = generate_rust(&hir).expect("generación arena_basics");

    assert!(rust_src.contains("pub struct BlodusArena"));
    assert!(rust_src.contains("chunks: Vec<Vec<u64>>"));
    assert!(rust_src.contains("BlodusArena::new(4096)"));
    assert!(rust_src.contains("BlodusArena::new(16)"));
    assert!(rust_src.contains("a.alloc_array(0, 7)"));
    assert!(rust_src.contains("a.alloc_array_mut(3, 1)"));
    assert!(rust_src.contains("sum_read(&*rw)"));

    let stdout = assert_rustc_zero_warnings_and_run(&rust_src, "arena_basics_bin");
    let lines: Vec<&str> = stdout.lines().collect();
    // ro = 30, rw = [6, 20, 1] -> 27; total = 57
    // c1 = 8, c2 = 12 -> 20
    assert_eq!(lines, vec!["blodus", "57", "chunk_growth", "20"]);
}

#[test]
fn arena_helpers_return_str_slice_struct_enum_and_avoid_e0716_on_temp_slices() {
    let src = r#"
        struct Packet {
            label: str,
            items: [i64],
        }

        enum ResultBox {
            Empty,
            Pair(str, [i64]),
            Pack(Packet),
        }

        fn sum_read(xs: read [i64]) -> i64 uses(none) {
            let mut acc: i64 = 0;
            for i in 0..len(xs) {
                acc += xs[i];
            }
            return acc;
        }

        fn make_label(a: Arena, prefix: str) -> str uses(alloc) {
            arena scratch {
                let tmp = arena_concat_str(scratch, prefix, "_tmp");
                return arena_clone_str(a, tmp);
            }
        }

        fn make_from_temp_slice(a: write Arena, xs: read [i64]) -> [i64] uses(alloc) {
            let mut out = arena_alloc_array(a, len(xs), xs[0]);
            if len(xs) > 1 {
                out[1] = xs[1] * 10;
            }
            return out;
        }

        fn make_packet(a: write Arena, tag: str, x: i64, y: i64) -> Packet uses(alloc) {
            let lbl = make_label(a, tag);
            let mut arr = arena_alloc_array(a, 2, x);
            arr[1] = y * 10;
            return Packet { label: lbl, items: arr };
        }

        fn make_enum(a: write Arena, flag: bool, tag: str) -> ResultBox uses(alloc) {
            if flag {
                let p = make_packet(a, tag, 3, 4);
                return ResultBox::Pack(p);
            }
            let xs = arena_alloc_array(a, 2, 5);
            let s = arena_concat_str(a, tag, "_pair");
            return ResultBox::Pair(s, xs);
        }

        fn eval_box(rb: read ResultBox) -> i64 uses(none) {
            return match rb {
                ResultBox::Empty => 0,
                ResultBox::Pair(s, xs) => len(s) + sum_read(xs),
                ResultBox::Pack(p) => {
                    let lbl = p.label;
                    let its = p.items;
                    return len(lbl) + sum_read(its);
                }
            };
        }

        fn run_test(x: i64, y: i64) -> i64 uses(io, alloc) {
            arena a {
                let r_temp = make_from_temp_slice(a, [x, y]);
                let p = make_packet(a, "hi", x, y);
                let e1 = make_enum(a, true, "ok");
                let e2 = make_enum(a, false, "no");
                println(p.label);
                return sum_read(r_temp) + sum_read(p.items) + eval_box(e1) + eval_box(e2);
            }
        }

        fn main() uses(io, alloc) {
            println_int(run_test(2, 5));
        }
    "#;
    let hir = build_hir("arena_helpers.bld", src);
    let rust_src = generate_rust(&hir).expect("generación arena_helpers");

    // Verificar que `xs` en `make_from_temp_slice` NO está atado a `'a` (evita E0716).
    assert!(
        rust_src.contains(
            "pub fn make_from_temp_slice<'a>(a: &'a BlodusArena, xs: &[i64]) -> &'a [i64]"
        ),
        "firma esperada sin E0716:\n{rust_src}"
    );
    assert!(
        rust_src.contains("pub fn make_label<'a>(a: &'a BlodusArena, prefix: &str) -> &'a str"),
        "firma make_label:\n{rust_src}"
    );
    assert!(
        rust_src.contains(
            "pub fn make_packet<'a>(a: &'a BlodusArena, tag: &str, x: i64, y: i64) -> Packet<'a>"
        ),
        "firma make_packet:\n{rust_src}"
    );
    assert!(
        rust_src.contains("return &*out;"),
        "reborrow en return de &mut [i64]:\n{rust_src}"
    );

    assert_rustc_zero_warnings_lib(&rust_src, "arena_helpers_lib");
    let stdout = assert_rustc_zero_warnings_and_run(&rust_src, "arena_helpers_bin");
    // r_temp = [2, 50] -> 52
    // p.items = [2, 50] -> 52, p.label = "hi_tmp" (len 6)
    // e1 = Pack(Packet { label: "ok_tmp" (6), items: [3, 40] (43) }) -> 49
    // e2 = Pair("no_pair" (7), [5, 5] (10)) -> 17
    // total = 52 + 52 + 49 + 17 = 170
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(lines, vec!["hi_tmp", "170"]);
}

#[test]
fn arena_early_return_and_hot_module_compile_zero_warnings_and_execute() {
    let src = r#"
        hot_module mem {
            struct SliceHolder {
                tag: str,
                data: [i64],
            }

            fn build(a: write Arena, tag: str, count: i64) -> SliceHolder uses(alloc) {
                let mut arr = arena_alloc_array(a, count, 1);
                if count > 0 {
                    arr[0] = 99;
                }
                let s = arena_clone_str(a, tag);
                return SliceHolder { tag: s, data: arr };
            }
        }

        fn early(limit: i64) -> i64 uses(alloc) {
            arena a(64) {
                let arr = arena_alloc_array(a, 5, 3);
                let mut i = 0;
                while i < len(arr) {
                    if i == limit {
                        return arr[i] + 100;
                    }
                    i += 1;
                }
                let h = mem::build(a, "done", 2);
                return len(h.tag) + h.data[0] + h.data[1];
            }
        }

        fn main() uses(io, alloc) {
            print_int(early(2));
            print_str("|");
            println_int(early(99));
        }
    "#;
    let hir = build_hir("arena_early.bld", src);
    let rust_src = generate_rust(&hir).expect("generación arena_early");
    assert_rustc_zero_warnings_lib(&rust_src, "arena_early_lib");
    let stdout = assert_rustc_zero_warnings_and_run(&rust_src, "arena_early_bin");
    // early(2): 3 + 100 = 103
    // early(99): len("done")=4 + 99 + 1 = 104
    assert_eq!(stdout, "103|104");
}

#[test]
fn arena_alloc_array_with_ref_bearing_copy_types_executes_without_ub() {
    let src = r#"
        struct Box {
            label: str,
            score: i64,
        }

        fn main() uses(io, alloc) {
            arena a {
                let strs = arena_alloc_array(a, 3, "hi");
                let mut strs_mut = arena_alloc_array(a, 2, "init");
                strs_mut[1] = arena_clone_str(a, "mutated");

                let b0 = Box { label: arena_clone_str(a, "ok"), score: 7 };
                let boxes = arena_alloc_array(a, 3, b0);
                let mut boxes_mut = arena_alloc_array(a, 2, b0);
                boxes_mut[1] = Box { label: arena_clone_str(a, "updated"), score: 9 };

                println(strs[2]);
                println(strs_mut[1]);
                println(boxes[2].label);
                println(boxes_mut[1].label);
                println_int(boxes[0].score + boxes_mut[1].score);
            }
        }
    "#;
    let hir = build_hir("arena_ref_array.bld", src);
    let rust_src = generate_rust(&hir).expect("generación arena_ref_array");
    assert!(
        rust_src.contains("dst.add(i).write(init);"),
        "alloc_array debe inicializar elementos vía ptr::write antes de construir el slice:\n{rust_src}"
    );
    assert_rustc_zero_warnings_lib(&rust_src, "arena_ref_array_lib");
    let stdout = assert_rustc_zero_warnings_and_run(&rust_src, "arena_ref_array_bin");
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(lines, vec!["hi", "mutated", "ok", "updated", "16"]);
}

#[test]
fn index_into_lifetime_bearing_slices_ties_lifetimes_to_return() {
    let src = r#"
        struct Box {
            label: str,
            val: i64,
        }

        struct BoxHolder {
            items: [str],
        }

        enum StrEv {
            One(str),
            Many([str]),
        }

        fn first_str(xs: read [str]) -> str uses(none) {
            return xs[0];
        }

        fn first_box(xs: read [Box]) -> Box uses(none) {
            return xs[0];
        }

        fn via_let_and_field(h: read BoxHolder) -> str uses(none) {
            let s = h.items;
            return s[0];
        }

        fn via_match(ev: read StrEv) -> str uses(none) {
            return match ev {
                StrEv::One(s) => s,
                StrEv::Many(xs) => xs[0],
            };
        }

        fn main() uses(io, alloc) {
            arena a {
                let mut strs = arena_alloc_array(a, 2, "alpha");
                strs[0] = arena_concat_str(a, "head_", "str");
                let b0 = Box { label: arena_clone_str(a, "box_ok"), val: 42 };
                let boxes = arena_alloc_array(a, 2, b0);
                let holder = BoxHolder { items: strs };
                let ev = StrEv::Many(strs);

                println(first_str(strs));
                let fb = first_box(boxes);
                println(fb.label);
                println(via_let_and_field(holder));
                println(via_match(ev));
                println_int(fb.val);
            }
        }
    "#;
    let hir = build_hir("index_lifetimes.bld", src);
    let rust_src = generate_rust(&hir).expect("generación index_lifetimes");

    assert!(
        rust_src.contains("pub fn first_str<'a>(xs: &'a [&'a str]) -> &'a str"),
        "first_str debe propagar 'a:\n{rust_src}"
    );
    assert!(
        rust_src.contains("pub fn first_box<'a>(xs: &'a [Box<'a>]) -> Box<'a>"),
        "first_box debe propagar 'a:\n{rust_src}"
    );
    assert!(
        rust_src.contains("pub fn via_let_and_field<'a>(h: &BoxHolder<'a>) -> &'a str"),
        "via_let_and_field debe propagar 'a:\n{rust_src}"
    );
    assert!(
        rust_src.contains("pub fn via_match<'a>(ev: &StrEv<'a>) -> &'a str"),
        "via_match debe propagar 'a:\n{rust_src}"
    );

    assert_rustc_zero_warnings_lib(&rust_src, "index_lifetimes_lib");
    let stdout = assert_rustc_zero_warnings_and_run(&rust_src, "index_lifetimes_bin");
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(
        lines,
        vec!["head_str", "box_ok", "head_str", "head_str", "42"]
    );
}

#[test]
fn option_result_try_and_lifetimes_compile_zero_warnings_and_execute() {
    let src = r#"
        struct SliceBox {
            label: str,
            items: [i64],
        }

        struct OptHolder {
            maybe_tag: Option<str>,
            maybe_box: Option<SliceBox>,
        }

        fn find_box(flag: bool, a: Arena, xs: read [i64]) -> Option<SliceBox>
            uses(alloc)
        {
            if !flag {
                return Option::None;
            }
            let lbl = arena_clone_str(a, "boxed");
            return Option::Some(SliceBox { label: lbl, items: xs });
        }

        fn try_option_chain(flag: bool, a: Arena, xs: read [i64]) -> Option<i64>
            uses(alloc)
        {
            let b = find_box(flag, a, xs)?;
            let second: i64 = find_box(flag, a, xs)?.items[0];
            return Some(len(b.label) + second);
        }

        fn parse_positive(n: i64, a: Arena) -> Result<i64, str>
            uses(alloc)
        {
            if n <= 0 {
                return Result::Err(arena_clone_str(a, "non_positive"));
            }
            return Result::Ok(n * 10);
        }

        fn double_positive(n: i64, a: Arena) -> Result<i64, str>
            uses(alloc)
        {
            let v = parse_positive(n, a)?;
            return Ok(v + 5);
        }

        fn try_with_local_arena(flag: bool) -> Result<i64, str>
            uses(alloc)
        {
            arena scratch {
                let s = arena_clone_str(scratch, "ignored");
                let r: Result<i64, str> = match flag {
                    true => Ok(7 + str_len(s)),
                    false => Err("static_err"),
                };
                let val = r?;
                return Ok(val * 2);
            }
        }

        fn inspect_holder(h: read OptHolder) -> i64
            uses(none)
        {
            let tag_score = match h.maybe_tag {
                Option::Some(t) => str_len(t),
                Option::None => 0,
            };
            let box_score = match h.maybe_box {
                Some(b) => str_len(b.label) + b.items[0],
                None => 0,
            };
            return tag_score + box_score;
        }

        fn inspect_opt_ref(opt: read Option<str>) -> str
            uses(none)
        {
            return match opt {
                Some(s) => s,
                None => "empty",
            };
        }

        fn main()
            uses(io, alloc)
        {
            arena a {
                let xs = arena_alloc_array(a, 2, 4);
                let o1 = try_option_chain(true, a, xs);
                let o2 = try_option_chain(false, a, xs);
                let s1 = match o1 { Some(v) => v, None => -1 };
                let s2 = match o2 { Some(v) => v, None => -1 };

                let r1 = double_positive(3, a);
                let r2 = double_positive(0, a);
                let v1 = match r1 { Result::Ok(v) => v, Result::Err(_) => -99 };
                let v2 = match r2 {
                    Ok(_) => "bad",
                    Err(e) => e,
                };

                let r3 = try_with_local_arena(true);
                let r4 = try_with_local_arena(false);
                let v3 = match r3 { Ok(v) => v, Err(_) => -1 };
                let v4 = match r4 { Ok(_) => "bad", Err(e) => e };

                let h = OptHolder {
                    maybe_tag: Some("ok"),
                    maybe_box: Some(SliceBox { label: "box", items: [9] }),
                };
                let hs = inspect_holder(h);
                let rref = inspect_opt_ref(Some(arena_clone_str(a, "ref_ok")));

                println_int(s1);
                println_int(s2);
                println_int(v1);
                println(v2);
                println_int(v3);
                println(v4);
                println_int(hs);
                println(rref);
            }
        }
    "#;
    let hir = build_hir("option_result_try.bld", src);
    let rust_src = generate_rust(&hir).expect("generación option_result_try");

    assert!(
        !rust_src.contains("pub enum Option") && !rust_src.contains("pub enum Result"),
        "Option/Result no deben emitirse como enums implícitos:\n{rust_src}"
    );
    assert!(
        rust_src.contains(
            "pub fn double_positive<'a>(n: i64, a: &'a BlodusArena) -> Result<i64, &'a str>"
        ),
        "double_positive debe propagar 'a desde Result::Err vía '?':\n{rust_src}"
    );
    assert!(
        rust_src.contains("pub struct OptHolder<'a>"),
        "OptHolder debe propagar <'a> desde Option<str> / Option<SliceBox>:\n{rust_src}"
    );
    assert!(
        !rust_src.contains("(find_box(") && !rust_src.contains("(parse_positive("),
        "no debe emitir paréntesis redundantes alrededor de '?':\n{rust_src}"
    );

    assert_rustc_zero_warnings_lib(&rust_src, "option_result_try_lib");
    let stdout = assert_rustc_zero_warnings_and_run(&rust_src, "option_result_try_bin");
    let lines: Vec<&str> = stdout.lines().collect();
    // s1 = len("boxed") + 4 = 9, s2 = -1
    // v1 = 3*10 + 5 = 35, v2 = "non_positive"
    // v3 = (7 + len("ignored")) * 2 = 28, v4 = "static_err"
    // hs = 2 + (3 + 9) = 14, rref = "ref_ok"
    assert_eq!(
        lines,
        vec![
            "9",
            "-1",
            "35",
            "non_positive",
            "28",
            "static_err",
            "14",
            "ref_ok"
        ]
    );
}

#[test]
fn string_builtins_and_std_v2_modules_compile_zero_warnings_and_execute() {
    let std_str = include_str!("../../../std/string.bld");
    let std_arena = include_str!("../../../std/arena.bld");
    let driver = r#"
        fn standalone_len(s: str) -> i64 uses(none) {
            return str_len(s);
        }

        fn standalone_eq(a: str, b: str) -> bool uses(none) {
            return str_eq(a, b);
        }

        fn standalone_starts(s: str, p: str) -> bool uses(none) {
            return str_starts_with(s, p);
        }

        fn main() uses(io, alloc) {
            arena a {
                let s1 = arena::clone_str(a, "blodus");
                let s2 = arena::join_two(a, s1, "-", "v2");
                let s3 = string::concat_in_arena(a, s2, "!");
                let zs = arena::alloc_zeroed(a, 4);

                println(s3);
                println_int(standalone_len(s3));
                if standalone_eq(s1, "blodus") && !string::is_empty(s1) && standalone_starts(s3, "blodus-") && string::eq(s1, "blodus") && string::starts_with(s3, "blodus") {
                    println_int(len(zs) + zs[0] + zs[3]);
                } else {
                    println_int(-1);
                }
            }
        }
    "#;
    let combined = format!("{std_str}\n{std_arena}\n{driver}");
    let hir = build_hir("std_v2_combined.bld", &combined);
    let rust_src = generate_rust(&hir).expect("generación std v2");

    assert!(rust_src.contains("pub mod string {"));
    assert!(rust_src.contains("pub mod arena {"));
    assert!(rust_src.contains("s.len() as i64"));
    assert!(rust_src.contains("a == b"));
    assert!(rust_src.contains("s.starts_with(prefix)"));

    assert_rustc_zero_warnings_lib(&rust_src, "std_v2_lib");
    let stdout = assert_rustc_zero_warnings_and_run(&rust_src, "std_v2_bin");
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(lines, vec!["blodus-v2!", "10", "4"]);
}

#[test]
fn shadowing_option_result_prelude_names_compiles_zero_warnings_and_executes() {
    let src = r#"
        fn shadow_local() -> i64 uses(none) {
            let Some: i64 = 7;
            let Ok: i64 = 8;
            let Err: i64 = 9;
            let None: i64 = 10;
            return Some + Ok + Err + None;
        }

        fn shadow_param_and_pattern(Some: i64, opt: Option<i64>, res: Result<i64, i64>) -> i64
            uses(none)
        {
            let a = match opt {
                Option::Some(None) => None + Some,
                Option::None => 0,
            };
            let b = match res {
                Result::Ok(Ok) => Ok,
                Result::Err(Err) => Err,
            };
            let mut c: i64 = 0;
            for Some in 0..3 {
                c += Some;
            }
            return a + b + c;
        }

        fn main() uses(io) {
            println_int(shadow_local());
            println_int(shadow_param_and_pattern(5, Option::Some(10), Result::Ok(4)));
            println_int(shadow_param_and_pattern(5, Option::None, Result::Err(6)));
        }
    "#;
    let hir = build_hir("shadow_prelude.bld", src);
    let rust_src = generate_rust(&hir).expect("generación shadow_prelude");

    assert_rustc_zero_warnings_lib(&rust_src, "shadow_prelude_lib");
    let stdout = assert_rustc_zero_warnings_and_run(&rust_src, "shadow_prelude_bin");
    let lines: Vec<&str> = stdout.lines().collect();
    // shadow_local: 7 + 8 + 9 + 10 = 34
    // shadow_param_and_pattern(5, Some(10), Ok(4)): (10+5) + 4 + (0+1+2) = 22
    // shadow_param_and_pattern(5, None, Err(6)): 0 + 6 + 3 = 9
    assert_eq!(lines, vec!["34", "22", "9"]);
}
