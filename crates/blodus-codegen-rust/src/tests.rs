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

        fn static_box() -> SliceBox
            uses(none)
        {
            return SliceBox { label: "ok", items: [1, 2, 3] };
        }

        fn static_packet() -> Packet
            uses(none)
        {
            return Packet::Batch([4, 5, 6]);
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
            let b = static_box();
            let b_items = b.items;
            let p1 = static_packet();
            let p2 = Packet::Text("blodus");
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
        rust_src.contains("pub fn static_box() -> SliceBox<'static>"),
        "0 ref params retornando SliceBox debe usar 'static:\n{rust_src}"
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
