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

#[test]
fn typechecks_struct_chained_read_and_mutable_field_write() {
    let src = r#"
        struct Point { x: i64, y: i64 }
        struct Rect { top_left: Point, label: str }

        fn translate(p: write Point, dx: i64) uses(none) {
            p.x += dx;
        }

        fn demo() -> i64 uses(none) {
            let mut p = Point { x: 10, y: 20 };
            p.x = 30;
            translate(p, 5);
            let mut r = Rect { top_left: p, label: "box" };
            let x0 = r.top_left.x;
            r.top_left.y = 99;
            return x0 + r.top_left.y;
        }
    "#;
    let res = parse_and_check("struct_ok.bld", src);
    assert!(res.is_ok(), "diagnósticos: {:?}", res.diagnostics);
}

#[test]
fn rejects_struct_field_errors_and_immutable_or_non_lvalue_writes_e3007() {
    let src = r#"
        struct Point { x: i64, y: i64 }
        struct Dup { a: i64, a: i64 }

        fn make_point() -> Point uses(none) {
            return Point { x: 1, y: 2 };
        }

        fn immut_local() uses(none) {
            let p = Point { x: 1, y: 2 };
            p.x = 30;
        }

        fn read_param(p: read Point) uses(none) {
            p.x = 30;
        }

        fn non_lvalue() uses(none) {
            make_point().x = 30;
        }

        fn bad_literals() uses(none) {
            let a = Point { x: 1, x: 2, y: 3 };
            let b = Point { x: 1 };
            let c = Point { x: 1, y: 2, z: 3 };
            let d = Point { x: true, y: 2 };
            let eq = make_point() == make_point();
        }
    "#;
    let res = parse_and_check("struct_err.bld", src);
    assert!(!res.is_ok());
    assert!(
        res.diagnostics.iter().all(|d| d.code == "E3007"),
        "diags: {:?}",
        res.diagnostics
    );
    assert!(
        res.diagnostics.len() >= 8,
        "esperados >= 8 errores E3007, obtenidos {}: {:?}",
        res.diagnostics.len(),
        res.diagnostics
    );
}

#[test]
fn typechecks_enum_payloads_and_exhaustive_match_expr_and_stmt() {
    let src = r#"
        struct Point { x: i64, y: i64 }
        enum Color { Red, Blue }
        enum Event {
            Ping,
            Value(i64),
            Pair(i64, i64),
            At(Point),
            Tag(str, [i64]),
        }

        fn process(ev: Event, c: Color, b: bool, n: i64) -> i64 uses(io) {
            let same_color = c == Color::Red;
            let from_ev = match ev {
                Event::Ping => 0,
                Event::Value(v) => v,
                Event::Pair(x, y) => x + y,
                Event::At(p) => p.x + p.y,
                Event::Tag(s, xs) => len(s) + len(xs),
            };
            match ev {
                Event::Ping => { println("ping"); }
                _ => { println("other"); },
            }
            let from_bool = match b {
                true => 1,
                false => 0,
            };
            let from_int = match n {
                -1 => 10,
                0 => 20,
                _ => 30,
            };
            if same_color {
                return from_ev + from_bool + from_int;
            }
            return from_ev;
        }
    "#;
    let res = parse_and_check("enum_ok.bld", src);
    assert!(res.is_ok(), "diagnósticos: {:?}", res.diagnostics);
}

#[test]
fn rejects_non_exhaustive_match_with_deterministic_e3005_and_json() {
    let src = r#"
        enum Event { Ping, Value(i64), Pair(i64, i64) }

        fn miss_enum(ev: Event) -> i64 uses(none) {
            return match ev {
                Event::Ping => 1,
            };
        }

        fn miss_bool(b: bool) -> i64 uses(none) {
            return match b {
                true => 1,
            };
        }

        fn miss_int(n: i64) -> i64 uses(none) {
            return match n {
                0 => 1,
                1 => 2,
            };
        }
    "#;
    let res = parse_and_check("e3005.bld", src);
    assert!(!res.is_ok());
    assert_eq!(res.diagnostics.len(), 3, "diags: {:?}", res.diagnostics);

    let d_enum = &res.diagnostics[0];
    assert_eq!(d_enum.code, "E3005");
    assert_eq!(d_enum.kind.as_deref(), Some("non_exhaustive_match"));
    assert_eq!(d_enum.node_id.as_deref(), Some("miss_enum"));
    assert!(
        d_enum.message.contains("Event::Value") && d_enum.message.contains("Event::Pair"),
        "msg: {}",
        d_enum.message
    );
    let json = d_enum.to_json();
    assert!(json.contains("\"code\":\"E3005\""), "{json}");
    assert!(json.contains("\"kind\":\"non_exhaustive_match\""), "{json}");

    let d_bool = &res.diagnostics[1];
    assert_eq!(d_bool.code, "E3005");
    assert!(d_bool.message.contains("false"), "msg: {}", d_bool.message);

    let d_int = &res.diagnostics[2];
    assert_eq!(d_int.code, "E3005");
    assert!(d_int.message.contains("'_'"), "msg: {}", d_int.message);
}

#[test]
fn rejects_enum_arity_payload_eq_and_match_type_errors_e3007() {
    let src = r#"
        enum Event { Ping, Value(i64), Pair(i64, i64) }

        fn bad_calls() uses(none) {
            let a = Event::Value;
            let b = Event::Ping(1);
            let c = Event::Pair(1);
            let d = Event::Value("nope");
            let e = Event::Ping == Event::Value(1);
        }

        fn bad_match(ev: Event) -> i64 uses(none) {
            return match ev {
                Event::Ping => { let _x = 1; },
                Event::Value(v, extra) => v,
                Event::Pair(a, a) => a,
                _ => "bad",
            };
        }
    "#;
    let res = parse_and_check("enum_err.bld", src);
    assert!(!res.is_ok());
    assert!(
        res.diagnostics.iter().all(|d| d.code == "E3007"),
        "diags: {:?}",
        res.diagnostics
    );
    assert!(res.diagnostics.len() >= 8, "diags: {:?}", res.diagnostics);
}

#[test]
fn detects_recursive_type_cycles_e3006_while_allowing_slice_indirection() {
    let bad_direct = r#"
        struct Node { val: i64, next: Node }
    "#;
    let res_direct = parse_and_check("cycle_direct.bld", bad_direct);
    assert!(!res_direct.is_ok());
    assert_eq!(res_direct.diagnostics.len(), 1);
    assert_eq!(res_direct.diagnostics[0].code, "E3006");
    assert_eq!(
        res_direct.diagnostics[0].kind.as_deref(),
        Some("recursive_type_cycle")
    );
    assert!(
        res_direct.diagnostics[0].message.contains("Node -> Node"),
        "msg: {}",
        res_direct.diagnostics[0].message
    );

    let bad_indirect = r#"
        struct A { b: B }
        enum B { Wrap(A), Empty }
    "#;
    let res_indirect = parse_and_check("cycle_indirect.bld", bad_indirect);
    assert!(!res_indirect.is_ok());
    assert_eq!(res_indirect.diagnostics.len(), 1);
    assert_eq!(res_indirect.diagnostics[0].code, "E3006");
    assert!(
        res_indirect.diagnostics[0].message.contains("A -> B -> A"),
        "msg: {}",
        res_indirect.diagnostics[0].message
    );

    let ok_indirect = r#"
        struct ListNode { val: i64, children: [ListNode] }
        enum Tree { Leaf(i64), Branch([Tree]) }
    "#;
    let res_ok = parse_and_check("cycle_ok.bld", ok_indirect);
    assert!(res_ok.is_ok(), "diagnósticos: {:?}", res_ok.diagnostics);
}

#[test]
fn checks_effects_and_for_immutability_inside_match_arms() {
    let src = r#"
        enum Mode { Fast, Safe }

        fn bad(m: Mode, n: i64) uses(none) {
            for i in 0..n {
                match m {
                    Mode::Fast => { i = 10; }
                    Mode::Safe => { println("safe"); }
                }
            }
        }
    "#;
    let res = parse_and_check("match_effects.bld", src);
    assert!(!res.is_ok());
    let codes: Vec<&str> = res.diagnostics.iter().map(|d| d.code.as_str()).collect();
    assert!(codes.contains(&"E3004"), "diags: {:?}", res.diagnostics);
    assert!(codes.contains(&"E3001"), "diags: {:?}", res.diagnostics);
}

#[test]
fn checks_alloc_effect_and_arena_builtin_types() {
    let ok_src = r#"
        struct Packet { label: str, items: [i64] }

        fn make_packet(a: write Arena, prefix: str, n: i64) -> Packet uses(alloc) {
            let s = arena_concat_str(a, prefix, "_ok");
            let xs = arena_alloc_array(a, n, 42);
            return Packet { label: s, items: xs };
        }

        fn run() -> i64 uses(io, alloc) {
            arena a(4096) {
                let p = make_packet(a, "pkt", 3);
                let cloned = arena_clone_str(a, p.label);
                println(cloned);
                return p.items[0];
            }
        }
    "#;
    let res_ok = parse_and_check("arena_ok.bld", ok_src);
    assert!(res_ok.is_ok(), "diagnósticos: {:?}", res_ok.diagnostics);

    let missing_alloc = r#"
        fn alloc_helper(a: Arena) -> str uses(alloc) {
            return arena_clone_str(a, "x");
        }

        fn missing_block() uses(none) {
            arena a {
                let _x = 1;
            }
        }

        fn missing_builtin(a: Arena) uses(io) {
            let _s = arena_clone_str(a, "hi");
            println("ok");
        }

        fn missing_transitive(a: Arena) uses(none) {
            let _s = alloc_helper(a);
        }
    "#;
    let res_err = parse_and_check("missing_alloc.bld", missing_alloc);
    assert!(!res_err.is_ok());
    assert_eq!(res_err.diagnostics.len(), 3, "{:?}", res_err.diagnostics);
    assert!(res_err
        .diagnostics
        .iter()
        .all(|d| d.code == "E3001" && d.message.contains("alloc")));

    let bad_types = r#"
        fn bad(a: Arena, n: i64) uses(alloc) {
            arena b("not_int") {
                let _x = 1;
            }
            let _e1 = arena_alloc_array(n, 4, 0);
            let _e2 = arena_alloc_array(a, "len", 0);
            let _e3 = arena_alloc_array(a, 4);
            let _e4 = arena_clone_str(a, 123);
            let _e5 = arena_concat_str(a, "a", 2);
            let _e6 = a == a;
        }
    "#;
    let res_types = parse_and_check("arena_e3007.bld", bad_types);
    assert!(!res_types.is_ok());
    assert!(
        res_types.diagnostics.iter().all(|d| d.code == "E3007"),
        "diags: {:?}",
        res_types.diagnostics
    );
    assert!(
        res_types.diagnostics.len() >= 7,
        "esperados >= 7 E3007, obtenidos {}: {:?}",
        res_types.diagnostics.len(),
        res_types.diagnostics
    );
}

#[test]
fn escape_analysis_rejects_dangling_returns_and_assignments_e3008() {
    let bad_src = r#"
        struct Wrap { label: str, items: [i64] }
        enum Boxed { Items([i64]), Text(str) }

        fn ret_stack_lit() -> [i64] uses(none) {
            return [1, 2, 3];
        }

        fn ret_stack_struct() -> Wrap uses(none) {
            let w = Wrap { label: "ok", items: [1, 2] };
            return w;
        }

        fn ret_stack_enum() -> Boxed uses(none) {
            return Boxed::Items([4, 5]);
        }

        fn ret_local_arena_str() -> str uses(alloc) {
            arena a {
                let s = arena_clone_str(a, "local");
                return s;
            }
        }

        fn helper(a: Arena) -> str uses(alloc) {
            return arena_clone_str(a, "via_helper");
        }

        fn ret_via_helper_local_arena() -> str uses(alloc) {
            arena a {
                let s = helper(a);
                return s;
            }
        }

        fn ret_arena_handle(a: Arena) -> Arena uses(none) {
            return a;
        }

        fn escape_outer_let() -> str uses(alloc) {
            let mut outer = "init";
            arena a {
                outer = arena_clone_str(a, "escaped");
            }
            return outer;
        }

        fn escape_nested_arena() uses(alloc) {
            arena outer_a {
                let mut s = arena_clone_str(outer_a, "outer");
                arena inner_a {
                    s = arena_clone_str(inner_a, "inner");
                }
            }
        }

        fn escape_write_param_stack(w: write Wrap) uses(none) {
            w.items = [1, 2, 3];
        }

        fn loop_carried_stack_escape(xs: [i64], n: i64) -> [i64] uses(none) {
            let mut cur = xs;
            let mut i = 0;
            while i < n {
                if i == 2 {
                    return cur;
                }
                cur = [9, 8];
                i += 1;
            }
            return xs;
        }
    "#;
    let res = parse_and_check("escape_bad.bld", bad_src);
    assert!(!res.is_ok());
    assert!(
        res.diagnostics
            .iter()
            .all(|d| d.code == "E3008" && d.kind.as_deref() == Some("dangling_escape")),
        "todos deben ser E3008 dangling_escape: {:?}",
        res.diagnostics
    );
    assert!(
        res.diagnostics.len() >= 10,
        "esperados >= 10 E3008, obtenidos {}: {:?}",
        res.diagnostics.len(),
        res.diagnostics
    );
}

#[test]
fn escape_analysis_allows_static_param_and_param_arena_returns() {
    let ok_src = r#"
        struct Wrap { label: str, items: [i64] }
        enum Msg { Text(str), Pair(str, [i64]) }

        fn ret_static() -> str uses(none) {
            return "hola";
        }

        fn ret_param_slice(xs: read [i64]) -> [i64] uses(none) {
            return xs;
        }

        fn ret_param_arena_msg(a: write Arena, tag: str) -> Msg uses(alloc) {
            arena scratch {
                let tmp = arena_concat_str(scratch, tag, "_tmp");
                let copied = arena_clone_str(a, tmp);
                let arr = arena_alloc_array(a, 3, 9);
                return Msg::Pair(copied, arr);
            }
        }

        fn local_arena_scalar_ok() -> i64 uses(alloc) {
            arena a {
                let mut s = arena_clone_str(a, "abc");
                s = arena_concat_str(a, s, "de");
                let xs = arena_alloc_array(a, 2, 10);
                let w = Wrap { label: s, items: xs };
                return len(w.label) + w.items[0];
            }
        }

        fn local_stack_scalar_ok() -> i64 uses(none) {
            let xs = [10, 20, 30];
            return xs[1];
        }
    "#;
    let res = parse_and_check("escape_ok.bld", ok_src);
    assert!(
        res.is_ok(),
        "diagnósticos inesperados: {:?}",
        res.diagnostics
    );
}

#[test]
fn escape_analysis_catches_write_helper_escapes_and_multi_step_loops() {
    let bad_write_and_loop = r#"
        struct BoxStr { s: str }
        struct BoxItems { items: [i64] }

        fn set_str(dst: write BoxStr, val: str) uses(none) {
            dst.s = val;
        }

        fn set_items(dst: write BoxItems, val: [i64]) uses(none) {
            dst.items = val;
        }

        fn escape_via_write_helper_local_arena() -> str uses(alloc) {
            let mut b = BoxStr { s: "init" };
            arena a {
                let local_s = arena_clone_str(a, "dangling");
                set_str(b, local_s);
            }
            return b.s;
        }

        fn escape_via_write_helper_local_stack(out: write BoxItems) uses(none) {
            set_items(out, [111, 222, 333]);
        }

        fn three_step_loop_escape(xs: [i64], n: i64) -> [i64] uses(none) {
            let mut a = xs;
            let mut b = xs;
            let mut c = xs;
            let mut i = 0;
            while i < n {
                if i == 4 {
                    return a;
                }
                a = b;
                b = c;
                c = [1, 2, 3];
                i += 1;
            }
            return xs;
        }
    "#;
    let res_bad = parse_and_check("escape_write_loop_bad.bld", bad_write_and_loop);
    assert!(!res_bad.is_ok());
    assert!(
        res_bad
            .diagnostics
            .iter()
            .all(|d| d.code == "E3008" && d.kind.as_deref() == Some("dangling_escape")),
        "esperados solo E3008: {:?}",
        res_bad.diagnostics
    );
    let fn_ids: Vec<_> = res_bad
        .diagnostics
        .iter()
        .filter_map(|d| d.node_id.as_deref())
        .collect();
    assert!(
        fn_ids.contains(&"escape_via_write_helper_local_arena"),
        "falta escape_via_write_helper_local_arena: {:?}",
        res_bad.diagnostics
    );
    assert!(
        fn_ids.contains(&"escape_via_write_helper_local_stack"),
        "falta escape_via_write_helper_local_stack: {:?}",
        res_bad.diagnostics
    );
    assert!(
        fn_ids.contains(&"three_step_loop_escape"),
        "falta three_step_loop_escape: {:?}",
        res_bad.diagnostics
    );

    let ok_write_arena = r#"
        fn copy_into_arena(out_a: write Arena, local_s: str) -> str uses(alloc) {
            return arena_clone_str(out_a, local_s);
        }

        fn caller(out_a: write Arena) -> str uses(alloc) {
            arena scratch {
                let local_s = arena_clone_str(scratch, "ok");
                let _ignored = copy_into_arena(out_a, local_s);
                return arena_clone_str(out_a, "done");
            }
        }
    "#;
    let res_ok = parse_and_check("escape_write_arena_ok.bld", ok_write_arena);
    assert!(
        res_ok.is_ok(),
        "diagnósticos inesperados en write Arena helper: {:?}",
        res_ok.diagnostics
    );
}

#[test]
fn typechecks_option_result_short_and_qualified_try_and_str_builtins() {
    let ok_src = r#"
        struct Pair { a: i64, b: str }
        enum Mode { Fast, Safe }

        fn helper_opt(flag: bool) -> Option<Pair> uses(none) {
            if flag {
                return Some(Pair { a: 7, b: "ok" });
            }
            return Option::None;
        }

        fn helper_res(flag: bool) -> Result<i64, Mode> uses(none) {
            let p = match helper_opt(flag) {
                Some(pair) => pair,
                None => {
                    return Err(Mode::Safe);
                }
            };
            if str_eq(p.b, "ok") && str_starts_with(p.b, "o") {
                return Result::Ok(p.a + str_len(p.b));
            }
            return Result::Err(Mode::Fast);
        }

        fn propagate_chain(flag: bool) -> Result<i64, Mode> uses(none) {
            let x = helper_res(flag)?;
            return Ok(x + 1);
        }

        fn opt_field_chain(flag: bool) -> Option<i64> uses(none) {
            let a = helper_opt(flag)?.a;
            return Option::Some(a);
        }

        fn nested_opt_res(x: Option<Result<i64, str>>) -> Result<i64, str> uses(none) {
            return match x {
                Option::Some(r) => Ok(r?),
                Option::None => Err("missing"),
            };
        }

        hot_module shadow {
            fn Some(x: i64) -> i64 uses(none) {
                return x + 1;
            }

            fn shadowing_test() -> i64 uses(none) {
                let None = 10;
                return Some(None);
            }
        }
    "#;
    let res = parse_and_check("opt_res_ok.bld", ok_src);
    assert!(
        res.is_ok(),
        "diagnósticos inesperados: {:?}",
        res.diagnostics
    );

    // Verificar serialización canónica en HIR para SMG
    let n_opt = res.module.get(&NodeId::from("helper_opt")).unwrap();
    assert!(
        n_opt.normalized_signature().contains("->Option<Pair>;"),
        "sig: {}",
        n_opt.normalized_signature()
    );
    let n_prop = res.module.get(&NodeId::from("propagate_chain")).unwrap();
    assert!(
        n_prop
            .normalized_signature()
            .contains("->Result<i64,Mode>;"),
        "sig: {}",
        n_prop.normalized_signature()
    );
    assert!(
        n_prop.normalized_body().contains("try(helper_res(flag))"),
        "body: {}",
        n_prop.normalized_body()
    );
}

#[test]
fn reports_e3005_non_exhaustive_option_and_result_matches() {
    let bad_src = r#"
        fn miss_none(o: Option<i64>) -> i64 uses(none) {
            return match o {
                Some(x) => x,
            };
        }
        fn miss_some(o: Option<i64>) -> i64 uses(none) {
            return match o {
                Option::None => 0,
            };
        }
        fn miss_err(r: Result<i64, str>) -> i64 uses(none) {
            return match r {
                Ok(x) => x,
            };
        }
        fn miss_ok(r: Result<i64, str>) -> i64 uses(none) {
            return match r {
                Result::Err(_) => -1,
            };
        }
        fn wildcard_ok(o: Option<i64>, r: Result<i64, str>) -> i64 uses(none) {
            let a = match o {
                Some(x) => x,
                _ => 0,
            };
            let b = match r {
                Err(_) => 0,
                _ => 1,
            };
            return a + b;
        }
    "#;
    let res = parse_and_check("e3005_opt_res.bld", bad_src);
    assert!(!res.is_ok());
    assert_eq!(res.diagnostics.len(), 4, "diags: {:?}", res.diagnostics);
    assert!(res
        .diagnostics
        .iter()
        .all(|d| d.code == "E3005" && d.kind.as_deref() == Some("non_exhaustive_match")));
}

#[test]
fn detects_e3006_cycle_through_option_and_allows_slice_indirection() {
    let bad_cycle = r#"
        struct Bad { next: Option<Bad> }
    "#;
    let res_bad = parse_and_check("cycle_opt.bld", bad_cycle);
    assert!(!res_bad.is_ok());
    assert!(res_bad
        .diagnostics
        .iter()
        .any(|d| d.code == "E3006" && d.kind.as_deref() == Some("recursive_type_cycle")));

    let ok_indirection = r#"
        struct Node { val: i64, next: Option<[Node]> }
    "#;
    let res_ok = parse_and_check("indirection_opt.bld", ok_indirection);
    assert!(res_ok.is_ok(), "diags: {:?}", res_ok.diagnostics);
}

#[test]
fn reports_e3007_for_option_result_arity_equality_and_str_builtins() {
    let bad_src = r#"
        fn bad_types(
            a: Option<i64, str>,
            b: Result<i64>,
            c: i64<str>,
            o1: Option<i64>,
            o2: Option<i64>,
            r1: Result<i64, str>,
            r2: Result<i64, str>
        ) -> i64 uses(none) {
            let _eq1 = o1 == o2;
            let _eq2 = r1 != r2;
            let _c1: Option<i64> = Some("wrong");
            let _c2 = Some();
            let _c3 = Ok(1, 2);
            let _c4 = None(1);
            let _s1 = str_len(123);
            let _s2 = str_eq("a", 2);
            let _s3 = str_starts_with("abc");
            return 0;
        }
    "#;
    let res = parse_and_check("e3007_opt_res.bld", bad_src);
    assert!(!res.is_ok());
    assert!(
        res.diagnostics.iter().all(|d| d.code == "E3007"),
        "diags: {:?}",
        res.diagnostics
    );
    assert!(
        res.diagnostics.len() >= 12,
        "esperados >= 12 E3007, obtenidos {}: {:?}",
        res.diagnostics.len(),
        res.diagnostics
    );
}

#[test]
fn reports_e3009_invalid_try_operator_in_text_and_json() {
    let bad_src = r#"
        component Pos { x: i64 }

        fn in_contract(o: Option<i64>) -> i64
            uses(none)
            requires o? > 0
        {
            return 1;
        }

        fn in_void_fn(o: Option<i64>) uses(none) {
            let _x = o?;
        }

        system in_sys(o: Option<i64>, query: [read Pos]) uses(none) {
            let _x = o?;
        }

        fn non_opt_res(x: i64) -> Option<i64> uses(none) {
            let _y = x?;
            return None;
        }

        fn opt_in_res_fn(o: Option<i64>) -> Result<i64, str> uses(none) {
            let x = o?;
            return Ok(x);
        }

        fn res_in_opt_fn(r: Result<i64, str>) -> Option<i64> uses(none) {
            let x = r?;
            return Some(x);
        }

        fn mismatched_err_type(r: Result<i64, u8>) -> Result<i64, i64> uses(none) {
            let x = r?;
            return Ok(x);
        }
    "#;
    let res = parse_and_check("e3009.bld", bad_src);
    assert!(!res.is_ok());
    assert_eq!(res.diagnostics.len(), 7, "diags: {:?}", res.diagnostics);
    for d in &res.diagnostics {
        assert_eq!(d.code, "E3009", "diag: {d:?}");
        assert_eq!(d.kind.as_deref(), Some("invalid_try_operator"));
        let json = d.to_json();
        assert!(json.contains("\"code\":\"E3009\""), "json: {json}");
        assert!(
            json.contains("\"kind\":\"invalid_try_operator\""),
            "json: {json}"
        );
    }
}

#[test]
fn escape_analysis_checks_option_result_returns_try_and_match_bindings() {
    let bad_src = r#"
        fn ret_some_local_arena() -> Option<str> uses(alloc) {
            arena a {
                let s = arena_clone_str(a, "local");
                return Some(s);
            }
        }

        fn ret_ok_local_stack() -> Result<[i64], str> uses(none) {
            return Ok([1, 2, 3]);
        }

        fn ret_err_local_arena() -> Result<i64, str> uses(alloc) {
            arena a {
                let e = arena_clone_str(a, "err_local");
                return Err(e);
            }
        }

        fn try_early_err_local_arena(out_a: write Arena, flag: bool) -> Result<str, str> uses(alloc) {
            arena scratch {
                let r: Result<str, str> = match flag {
                    true => Ok(arena_clone_str(out_a, "ok")),
                    false => Err(arena_clone_str(scratch, "bad_err")),
                };
                let ok_s = r?;
                return Ok(ok_s);
            }
        }

        fn match_binding_escape() -> str uses(alloc) {
            arena a {
                let opt = Some(arena_clone_str(a, "bound"));
                return match opt {
                    Some(s) => s,
                    None => "fallback",
                };
            }
        }
    "#;
    let res_bad = parse_and_check("escape_opt_res_bad.bld", bad_src);
    assert!(!res_bad.is_ok());
    assert_eq!(res_bad.diagnostics.len(), 5, "{:?}", res_bad.diagnostics);
    assert!(
        res_bad
            .diagnostics
            .iter()
            .all(|d| d.code == "E3008" && d.kind.as_deref() == Some("dangling_escape")),
        "diags: {:?}",
        res_bad.diagnostics
    );

    let ok_src = r#"
        fn try_ok_local_with_static_err(out_a: write Arena, flag: bool) -> Result<str, str> uses(alloc) {
            arena scratch {
                let r: Result<str, str> = match flag {
                    true => Ok(arena_clone_str(scratch, "tmp_ok")),
                    false => Err("static_err"),
                };
                let tmp = r?;
                return Ok(arena_clone_str(out_a, tmp));
            }
        }

        fn match_scalar_from_local_arena_option() -> Option<i64> uses(alloc) {
            arena scratch {
                let opt = Some(arena_clone_str(scratch, "hello"));
                return match opt {
                    Some(s) => Some(str_len(s)),
                    None => None,
                };
            }
        }
    "#;
    let res_ok = parse_and_check("escape_opt_res_ok.bld", ok_src);
    assert!(res_ok.is_ok(), "diags: {:?}", res_ok.diagnostics);
}
