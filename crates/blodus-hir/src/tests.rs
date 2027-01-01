use blodus_ast::{BinaryOp, DiagnosticPhase};
use blodus_parser::parse;

use crate::{lower_and_check, HirNodeKind, HirStmtKind, NodeId, CRATE_NAME};

fn parse_and_check(file: &str, src: &str) -> crate::HirCheckResult {
    let parsed = parse(file, src);
    assert!(
        parsed.is_ok(),
        "errores de parseo: {:?}",
        parsed.diagnostics
    );
    lower_and_check(&parsed.program)
}

#[test]
fn identifies_crate() {
    assert_eq!(CRATE_NAME, "blodus-hir");
}

#[test]
fn pure_fn_cannot_call_net_fn() {
    let src = r#"
        fn enviar_paquete() uses(net) {
        }

        fn calcular_ruta() uses(none) {
            enviar_paquete();
        }
    "#;
    let res = parse_and_check("red.bld", src);
    assert!(!res.is_ok());
    assert_eq!(res.diagnostics.len(), 1);
    let diag = &res.diagnostics[0];
    assert_eq!(diag.phase, DiagnosticPhase::Hir);
    assert_eq!(diag.code, "E3001");
    assert_eq!(diag.node_id.as_deref(), Some("calcular_ruta"));
    assert!(diag.message.contains("'net'"), "msg: {}", diag.message);

    let json = diag.to_json();
    assert!(json.contains("\"status\":\"error\""), "json: {json}");
    assert!(json.contains("\"phase\":\"hir\""), "json: {json}");
    assert!(json.contains("\"code\":\"E3001\""), "json: {json}");
}

#[test]
fn fn_with_net_can_call_net_and_pure_fns() {
    let src = r#"
        fn helper_puro() uses(none) {}
        fn enviar() uses(net) {}
        fn servicio() uses(net) {
            helper_puro();
            enviar();
        }
    "#;
    let res = parse_and_check("ok.bld", src);
    assert!(res.is_ok(), "diagnósticos: {:?}", res.diagnostics);
}

#[test]
fn fn_with_subset_effects_fails_on_missing_effect() {
    let src = r#"
        fn sincronizar() uses(disk, net) {}
        fn guardar_local() uses(disk) {
            sincronizar();
        }
    "#;
    let res = parse_and_check("subset.bld", src);
    assert!(!res.is_ok());
    assert_eq!(res.diagnostics[0].code, "E3001");
    assert!(res.diagnostics[0].message.contains("'net'"));
    assert!(!res.diagnostics[0].message.contains("'disk'"));
}

#[test]
fn fn_with_superset_effects_succeeds() {
    let src = r#"
        fn leer_socket() uses(net) {}
        fn gateway() uses(disk, net, mem_alloc) {
            leer_socket();
        }
    "#;
    let res = parse_and_check("superset.bld", src);
    assert!(res.is_ok(), "diagnósticos: {:?}", res.diagnostics);
}

#[test]
fn hot_module_local_and_qualified_calls_checked() {
    let src = r#"
        hot_module red {
            fn emitir_alerta() uses(net) {}
            fn procesar() uses(none) {
                emitir_alerta();
                red::emitir_alerta();
            }
        }
    "#;
    let res = parse_and_check("hm.bld", src);
    assert!(!res.is_ok());
    assert_eq!(res.diagnostics.len(), 2);
    for d in &res.diagnostics {
        assert_eq!(d.code, "E3001");
        assert_eq!(d.node_id.as_deref(), Some("red::procesar"));
    }
}

#[test]
fn system_pure_cannot_call_impure_fn_inside_parallel_for() {
    let src = r#"
        component Posicion { x: f32 }
        fn log_red() uses(net) {}

        system mover(query: [write Posicion]) uses(none) {
            parallel for u in query {
                log_red();
            }
        }
    "#;
    let res = parse_and_check("sys.bld", src);
    assert!(!res.is_ok());
    assert_eq!(res.diagnostics[0].code, "E3001");
    assert_eq!(res.diagnostics[0].node_id.as_deref(), Some("mover"));
}

#[test]
fn system_cannot_use_clock_effect() {
    let src = r#"
        component Posicion { x: f32 }
        system reloj_prohibido(query: [read Posicion]) uses(clock) {}
    "#;
    let res = parse_and_check("clock.bld", src);
    assert!(!res.is_ok());
    assert_eq!(res.diagnostics[0].code, "E3003");
    assert_eq!(
        res.diagnostics[0].node_id.as_deref(),
        Some("reloj_prohibido")
    );
}

#[test]
fn desugars_compound_assignments_and_else_if() {
    let src = r#"
        fn desugar(x: i32) uses(none) {
            let mut a = x;
            a += 1;
            if a > 10 {
                a -= 2;
            } else if a == 5 {
                a *= 3;
            } else {
                a /= 2;
            }
        }
    "#;
    let res = parse_and_check("desugar.bld", src);
    assert!(res.is_ok(), "diagnósticos: {:?}", res.diagnostics);
    let node = res.module.get(&NodeId::from("desugar")).unwrap();
    let HirNodeKind::Function(func) = &node.kind else {
        panic!("se esperaba Function");
    };

    // a += 1 -> a = a + 1
    match &func.body.stmts[1].kind {
        HirStmtKind::Assign { value, .. } => {
            assert!(matches!(
                value.kind,
                crate::HirExprKind::Binary {
                    op: BinaryOp::Add,
                    ..
                }
            ));
        }
        other => panic!("se esperaba Assign desazucarado, se obtuvo {other:?}"),
    }

    // else if -> else { if ... }
    match &func.body.stmts[2].kind {
        HirStmtKind::If {
            else_branch: Some(els),
            ..
        } => {
            assert_eq!(els.stmts.len(), 1);
            assert!(matches!(els.stmts[0].kind, HirStmtKind::If { .. }));
        }
        other => panic!("se esperaba If con else desazucarado, se obtuvo {other:?}"),
    }
}

#[test]
fn lowers_reference_examples_a_and_b_cleanly() {
    let src_a = r#"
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
    let res_a = parse_and_check("sim.bld", src_a);
    assert!(res_a.is_ok(), "Ejemplo A falló: {:?}", res_a.diagnostics);

    let src_b = r#"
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
    let res_b = parse_and_check("defensa.bld", src_b);
    assert!(res_b.is_ok(), "Ejemplo B falló: {:?}", res_b.diagnostics);
    assert!(res_b
        .module
        .get(&NodeId::from("filtro_trafico::evaluar_amenaza"))
        .is_some());
}

#[test]
fn builds_dependency_and_caller_graph_and_normalizes_body() {
    let src_v1 = r#"
        fn hoja(x: i32) -> i32 uses(none) {
            return x + 1;
        }
        fn raiz(x: i32) -> i32 uses(none) {
            return hoja(x);
        }
    "#;
    let src_v2 = r#"
        fn hoja(x: i32) -> i32 uses(none) {
            // comentario agregado
            return   x   +   1;
        }
        fn raiz(x: i32) -> i32 uses(none) {
            return hoja(x);
        }
    "#;

    let r1 = parse_and_check("v1.bld", src_v1);
    let r2 = parse_and_check("v2.bld", src_v2);
    assert!(r1.is_ok() && r2.is_ok());

    let raiz_id = NodeId::from("raiz");
    let hoja_id = NodeId::from("hoja");

    assert!(r1.module.dependencies_of(&raiz_id).contains(&hoja_id));
    assert!(r1.module.callers_of(&hoja_id).contains(&raiz_id));

    let body1 = r1.module.get(&hoja_id).unwrap().normalized_body();
    let body2 = r2.module.get(&hoja_id).unwrap().normalized_body();
    assert_eq!(body1, body2);
}

#[test]
fn reports_duplicate_node_id() {
    let src = r#"
        fn dup() uses(none) {}
        fn dup() uses(none) {}
    "#;
    let res = parse_and_check("dup.bld", src);
    assert!(!res.is_ok());
    assert_eq!(res.diagnostics[0].code, "E3002");
    assert_eq!(res.diagnostics[0].node_id.as_deref(), Some("dup"));
}

#[test]
fn lowers_while_for_arrays_and_desugars_method_len() {
    let src = r#"
        fn helper(v: i64) -> i64 uses(none) {
            return v + 1;
        }

        fn suma(arr: read [i64]) -> i64
            uses(none)
            ensures forall k in 0..arr.len() => arr[k] >= 0
        {
            let mut local: [i64] = [1, 2, 3];
            let mut i = 0;
            let mut total = 0;
            while i < arr.len()
                invariant i >= 0
                decreases arr.len() - i
            {
                total += arr[i];
                i += 1;
            }
            for k in 0..local.len()
                invariant k >= 0
            {
                local[k] += helper(k);
            }
            return total;
        }
    "#;
    let res = parse_and_check("loops_arrays.bld", src);
    assert!(res.is_ok(), "diagnósticos: {:?}", res.diagnostics);

    let suma_id = NodeId::from("suma");
    let helper_id = NodeId::from("helper");
    assert!(res.module.dependencies_of(&suma_id).contains(&helper_id));

    let node = res.module.get(&suma_id).unwrap();
    let sig = node.normalized_signature();
    assert!(sig.contains("read:[i64]"), "sig: {sig}");

    let body = node.normalized_body();
    assert!(body.contains("while((i<len(arr)))"), "body: {body}");
    assert!(body.contains("inv((i>=0));"), "body: {body}");
    assert!(body.contains("dec((len(arr)-i));"), "body: {body}");
    assert!(body.contains("for(k:0..len(local))"), "body: {body}");
    assert!(
        body.contains("set:local[k]=(local[k]+helper(k));"),
        "body: {body}"
    );

    let contracts = node.normalized_contracts();
    assert!(
        contracts.contains("forall(k:(0..len(arr))=>"),
        "contracts: {contracts}"
    );
}

#[test]
fn checks_effects_inside_while_for_and_array_expressions() {
    let src = r#"
        fn log_io(x: i64) uses(io) {}

        fn bad_loop(n: i64) uses(none) {
            let mut i = 0;
            while i < n {
                log_io(i);
                i += 1;
            }
        }

        fn bad_for(n: i64) uses(none) {
            for k in 0..n {
                let xs = [k];
                log_io(xs[0]);
            }
        }
    "#;
    let res = parse_and_check("effects_loop.bld", src);
    assert!(!res.is_ok());
    assert_eq!(res.diagnostics.len(), 2);
    assert!(res.diagnostics.iter().all(|d| d.code == "E3001"));
}

#[test]
fn rejects_reassigning_immutable_for_loop_binding() {
    let src = r#"
        fn mutate_for_var(n: i64) -> i64 uses(none) {
            let mut acc = 0;
            for i in 0..n {
                acc += i;
                i = n + 100;
            }
            return acc;
        }

        fn compound_mutate_nested_for_var(n: i64) -> i64 uses(none) {
            for i in 0..n {
                for j in 0..n {
                    i += 1;
                }
            }
            return 0;
        }
    "#;
    let res = parse_and_check("for_immut.bld", src);
    assert!(!res.is_ok());
    assert_eq!(res.diagnostics.len(), 2, "diags: {:?}", res.diagnostics);
    assert_eq!(res.diagnostics[0].code, "E3004");
    assert_eq!(
        res.diagnostics[0].node_id.as_deref(),
        Some("mutate_for_var")
    );
    assert_eq!(res.diagnostics[1].code, "E3004");
    assert_eq!(
        res.diagnostics[1].node_id.as_deref(),
        Some("compound_mutate_nested_for_var")
    );
}

#[test]
fn io_builtins_require_io_effect_while_pure_builtins_need_none() {
    let bad = r#"
        fn bad_print(x: i64) uses(none) {
            print_int(x);
            print_str("hi");
            println("line");
            println_int(x);
        }
    "#;
    let res_bad = parse_and_check("bad_io.bld", bad);
    assert!(!res_bad.is_ok());
    assert_eq!(res_bad.diagnostics.len(), 4);
    assert!(res_bad.diagnostics.iter().all(|d| d.code == "E3001"));
    assert!(res_bad
        .diagnostics
        .iter()
        .all(|d| d.message.contains("'io'")));

    let good = r#"
        import "std/io.bld";

        fn pure_helper(xs: read [i64]) -> i64 uses(none) {
            return len(xs) + abs(-3) + min(1, 2) + max(3, 4);
        }

        fn good_print(xs: read [i64]) uses(io) {
            let v = pure_helper(xs);
            print_int(v);
            print_str("ok");
            println("done");
            println_int(v);
        }
    "#;
    let res_good = parse_and_check("good_io.bld", good);
    assert!(res_good.is_ok(), "diagnósticos: {:?}", res_good.diagnostics);
}
