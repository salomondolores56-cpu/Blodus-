use std::cell::Cell;
use std::collections::BTreeMap;
use std::rc::Rc;

use blodus_ast::{CounterexampleValue, DiagnosticStatus};
use blodus_hir::{lower_and_check, lower_program, HirModule, NodeId};
use blodus_parser::parse;
use blodus_smg::SemanticGraph;

use crate::rational::Rational;
use crate::solver::{
    parse_z3_response, BuiltinSolver, SatResult, SmtBackend, SmtQuery, Z3ProcessSolver,
};
use crate::term::{ArithOp, CmpOp, QuantifierKind, Sort, Term, Value};
use crate::{NodeStatus, Verifier, CRATE_NAME, VERIFIER_VERSION};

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

fn builtin_verifier() -> Verifier {
    Verifier::new(Box::new(BuiltinSolver))
}

struct CountingBackend {
    inner: BuiltinSolver,
    calls: Rc<Cell<usize>>,
}

impl SmtBackend for CountingBackend {
    fn name(&self) -> &'static str {
        "counting-builtin"
    }

    fn check(&self, query: &SmtQuery) -> SatResult {
        self.calls.set(self.calls.get() + 1);
        self.inner.check(query)
    }
}

#[test]
fn identifies_crate() {
    assert_eq!(CRATE_NAME, "blodus-verifier");
}

#[test]
fn valid_inc_contract_is_unsat_and_verified() {
    let src = "fn inc(x: i32) -> i32 uses(none) requires x >= 0 && x < 1000 ensures result > x { return x + 1; }";
    let hir = build_hir("inc.bld", src);
    let (status, _, diags) = builtin_verifier().verify_function(&hir, &NodeId::from("inc"));
    assert_eq!(status, NodeStatus::Verified);
    assert!(diags.is_empty(), "diags inesperados: {diags:?}");
}

#[test]
fn broken_dec_contract_returns_e4001_json_with_counterexample() {
    let src = "fn dec(x: i32) -> i32 uses(none) requires x > -1000 && x < 1000 ensures result > x { return x - 1; }";
    let hir = build_hir("dec.bld", src);
    let (status, _, diags) = builtin_verifier().verify_function(&hir, &NodeId::from("dec"));
    assert_eq!(status, NodeStatus::Failed);
    assert_eq!(diags.len(), 1);
    let d = &diags[0];
    assert_eq!(d.code, "E4001");
    let ce = d
        .counterexample
        .as_ref()
        .expect("debe incluir contraejemplo");
    assert!(ce.contains_key("x"), "ce: {ce:?}");
    assert!(ce.contains_key("result"), "ce: {ce:?}");

    let json = d.to_json();
    assert!(json.contains("\"code\":\"E4001\""), "json: {json}");
    assert!(json.contains("\"phase\":\"verifier\""), "json: {json}");
    assert!(json.contains("\"counterexample\":{"), "json: {json}");
    assert!(json.contains("\"node_id\":\"dec\""), "json: {json}");
}

#[test]
fn rfc_example_b_verifies_cleanly() {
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
    let hir = build_hir("defensa.bld", src);
    let (status, _, diags) =
        builtin_verifier().verify_function(&hir, &NodeId::from("filtro_trafico::evaluar_amenaza"));
    assert_eq!(status, NodeStatus::Verified, "diags: {diags:?}");
    assert!(diags.is_empty(), "diags: {diags:?}");
}

#[test]
fn rfc_example_b_broken_reports_concrete_counterexample() {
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
                if tasa_rafaga > 20000 && p.entropia > 7.5 {
                    return Accion::Aislar;
                }
                return Accion::Permitir;
            }
        }
    "#;
    let hir = build_hir("defensa.bld", src);
    let (status, _, diags) =
        builtin_verifier().verify_function(&hir, &NodeId::from("filtro_trafico::evaluar_amenaza"));
    assert_eq!(status, NodeStatus::Failed);
    let d = diags
        .iter()
        .find(|d| d.code == "E4001")
        .expect("falta E4001");
    assert_eq!(
        d.node_id.as_deref(),
        Some("filtro_trafico::evaluar_amenaza")
    );
    let ce = d.counterexample.as_ref().unwrap();
    match ce.get("tasa_rafaga") {
        Some(CounterexampleValue::Int(v)) if *v > 10000 && *v <= 20000 => {}
        other => panic!("tasa_rafaga inesperada: {other:?}"),
    }
    match ce.get("p.entropia") {
        Some(CounterexampleValue::Float(v)) if *v > 7.5 => {}
        other => panic!("p.entropia inesperada: {other:?}"),
    }
    assert_eq!(
        ce.get("result"),
        Some(&CounterexampleValue::Str("Accion::Permitir".to_string()))
    );
}

#[test]
fn verifies_if_else_abs_val() {
    let src = "fn abs_val(x: i32) -> i32 uses(none) requires x > -1000 ensures result >= 0 { if x < 0 { return -x; } else { return x; } }";
    let hir = build_hir("abs.bld", src);
    let (status, _, diags) = builtin_verifier().verify_function(&hir, &NodeId::from("abs_val"));
    assert_eq!(status, NodeStatus::Verified, "diags: {diags:?}");
}

#[test]
fn verifies_let_assign_and_compound() {
    let src = "fn lin(x: i32) -> i32 uses(none) requires x >= 0 && x <= 1000 ensures result == 2 * x + 3 { let mut y = x; y = y * 2; y += 3; return y; }";
    let hir = build_hir("lin.bld", src);
    let (status, _, diags) = builtin_verifier().verify_function(&hir, &NodeId::from("lin"));
    assert_eq!(status, NodeStatus::Verified, "diags: {diags:?}");
}

#[test]
fn param_refinement_acts_as_assumption() {
    let ok_src =
        "fn esc(dt: f32 where dt > 0.0 && dt <= 1.0) -> f32 uses(none) ensures result <= 2.0 { return dt * 2.0; }";
    let bad_src = "fn esc(dt: f32) -> f32 uses(none) ensures result <= 2.0 { return dt * 2.0; }";

    let (s_ok, _, d_ok) =
        builtin_verifier().verify_function(&build_hir("ok.bld", ok_src), &NodeId::from("esc"));
    assert_eq!(s_ok, NodeStatus::Verified, "diags: {d_ok:?}");

    let (s_bad, _, d_bad) =
        builtin_verifier().verify_function(&build_hir("bad.bld", bad_src), &NodeId::from("esc"));
    assert_eq!(s_bad, NodeStatus::Failed);
    assert!(d_bad.iter().any(|d| d.code == "E4001"));
}

#[test]
fn alias_refinement_is_propagated() {
    let src = r#"
        type Porcentaje = u8 where self <= 100;
        fn doble(p: Porcentaje) -> u16 uses(none) ensures result <= 200 {
            return p * 2;
        }
    "#;
    let hir = build_hir("alias.bld", src);
    let (status, _, diags) = builtin_verifier().verify_function(&hir, &NodeId::from("doble"));
    assert_eq!(status, NodeStatus::Verified, "diags: {diags:?}");
}

#[test]
fn implicit_integer_bounds_are_enforced() {
    let ok_src = "fn g(n: u32) -> u32 uses(none) ensures result >= 0 { return n; }";
    let bad_src = "fn h(n: i32) -> i32 uses(none) ensures result >= 0 { return n; }";

    let (s_ok, _, d_ok) =
        builtin_verifier().verify_function(&build_hir("g.bld", ok_src), &NodeId::from("g"));
    assert_eq!(s_ok, NodeStatus::Verified, "diags: {d_ok:?}");

    let (s_bad, _, d_bad) =
        builtin_verifier().verify_function(&build_hir("h.bld", bad_src), &NodeId::from("h"));
    assert_eq!(s_bad, NodeStatus::Failed);
    let d = d_bad.iter().find(|d| d.code == "E4001").unwrap();
    assert_eq!(
        d.counterexample.as_ref().unwrap().get("n"),
        Some(&CounterexampleValue::Int(-1))
    );
}

#[test]
fn modular_calls_check_callee_requires_and_assume_ensures() {
    let src = r#"
        fn raiz(x: i32) -> i32 uses(none) requires x >= 0 ensures result >= 0 {
            return x;
        }
        fn usa(y: i32) -> i32 uses(none) {
            return raiz(y);
        }
        fn usa_ok(y: i32) -> i32 uses(none) requires y >= 5 ensures result >= 0 {
            return raiz(y);
        }
    "#;
    let hir = build_hir("mod.bld", src);

    let (s_bad, _, d_bad) = builtin_verifier().verify_function(&hir, &NodeId::from("usa"));
    assert_eq!(s_bad, NodeStatus::Failed);
    let err = d_bad
        .iter()
        .find(|d| d.code == "E4006")
        .expect("falta E4006");
    match err.counterexample.as_ref().unwrap().get("y") {
        Some(CounterexampleValue::Int(v)) if *v < 0 => {}
        other => panic!("y inesperado: {other:?}"),
    }

    let (s_ok, _, d_ok) = builtin_verifier().verify_function(&hir, &NodeId::from("usa_ok"));
    assert_eq!(s_ok, NodeStatus::Verified, "diags: {d_ok:?}");
}

#[test]
fn return_refinement_failure_reports_e4005() {
    let src = "fn pct(x: u8) -> u8 where self <= 100 uses(none) { return x; }";
    let hir = build_hir("pct.bld", src);
    let (status, _, diags) = builtin_verifier().verify_function(&hir, &NodeId::from("pct"));
    assert_eq!(status, NodeStatus::Failed);
    assert!(diags.iter().any(|d| d.code == "E4005"), "diags: {diags:?}");
}

#[test]
fn missing_return_reports_e4008() {
    let src = "fn mr(x: i32) -> i32 uses(none) { if x > 0 { return 1; } }";
    let hir = build_hir("mr.bld", src);
    let (status, _, diags) = builtin_verifier().verify_function(&hir, &NodeId::from("mr"));
    assert_eq!(status, NodeStatus::Failed);
    assert!(diags.iter().any(|d| d.code == "E4008"), "diags: {diags:?}");
}

#[test]
fn vacuous_precondition_emits_w4007_warning() {
    let src = "fn vac(x: i32) -> i32 uses(none) requires x > 5 requires x < 3 ensures result == 0 { return 1; }";
    let hir = build_hir("vac.bld", src);
    let (status, _, diags) = builtin_verifier().verify_function(&hir, &NodeId::from("vac"));
    assert_eq!(status, NodeStatus::Verified);
    assert!(diags
        .iter()
        .any(|d| d.code == "W4007" && d.status == DiagnosticStatus::Warning));
}

#[test]
fn rfc_example_a_system_reports_w4003_unsupported() {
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
    let hir = build_hir("sim.bld", src);
    let (status, _, diags) =
        builtin_verifier().verify_function(&hir, &NodeId::from("actualizar_unidades"));
    assert_eq!(status, NodeStatus::Unsupported);
    assert_eq!(diags.len(), 1);
    assert_eq!(diags[0].code, "W4003");
    assert_eq!(diags[0].status, DiagnosticStatus::Warning);
}

#[test]
fn nonlinear_arithmetic_is_sound_and_returns_e4002() {
    let src = "fn sq(x: i32) -> i32 uses(none) requires x > -100 && x < 100 ensures result >= 0 { return x * x; }";
    let hir = build_hir("sq.bld", src);
    let (status, _, diags) = builtin_verifier().verify_function(&hir, &NodeId::from("sq"));
    assert_eq!(status, NodeStatus::Failed);
    assert!(
        diags.iter().any(|d| d.code == "E4002"),
        "se esperaba E4002, diags: {diags:?}"
    );
    assert!(!diags.iter().any(|d| d.code == "E4001"));
}

#[test]
fn smg_cache_skips_unchanged_nodes_and_respects_isolation() {
    let v1 = r#"
        fn callee(x: i32) -> i32 uses(none) requires x >= 0 && x < 100 ensures result >= 0 {
            return x + 1;
        }
        fn caller(y: i32) -> i32 uses(none) requires y >= 0 && y < 100 ensures result >= 0 {
            return callee(y);
        }
    "#;
    let v2_body_only = r#"
        fn callee(x: i32) -> i32 uses(none) requires x >= 0 && x < 100 ensures result >= 0 {
            return x + 2;
        }
        fn caller(y: i32) -> i32 uses(none) requires y >= 0 && y < 100 ensures result >= 0 {
            return callee(y);
        }
    "#;
    let v3_contract = r#"
        fn callee(x: i32) -> i32 uses(none) requires x >= 1 && x < 100 ensures result >= 0 {
            return x + 2;
        }
        fn caller(y: i32) -> i32 uses(none) requires y >= 0 && y < 100 ensures result >= 0 {
            return callee(y);
        }
    "#;

    let calls = Rc::new(Cell::new(0usize));
    let verifier = Verifier::new(Box::new(CountingBackend {
        inner: BuiltinSolver,
        calls: Rc::clone(&calls),
    }));
    let mut smg = SemanticGraph::in_memory();

    // 1. Primera ejecución: ambos Verified.
    let hir1 = build_hir("m.bld", v1);
    let r1 = verifier.verify_module(&hir1, &mut smg);
    assert!(r1.is_ok(), "diags: {:?}", r1.diagnostics);
    assert_eq!(r1.count(NodeStatus::Verified), 2);
    let calls_after_1 = calls.get();
    assert!(calls_after_1 > 0);

    // 2. Segunda ejecución idéntica: ambos Cached, cero llamadas nuevas al solver.
    let r2 = verifier.verify_module(&hir1, &mut smg);
    assert_eq!(r2.count(NodeStatus::Cached), 2);
    assert_eq!(calls.get(), calls_after_1);

    // 3. Cambio solo de cuerpo en callee: caller Cached, callee reverificado.
    let hir2 = build_hir("m.bld", v2_body_only);
    let r3 = verifier.verify_module(&hir2, &mut smg);
    assert!(r3.is_ok());
    let callee_status = r3
        .nodes
        .iter()
        .find(|n| n.node_id == NodeId::from("callee"))
        .unwrap()
        .status;
    let caller_status = r3
        .nodes
        .iter()
        .find(|n| n.node_id == NodeId::from("caller"))
        .unwrap()
        .status;
    assert_eq!(callee_status, NodeStatus::Verified);
    assert_eq!(caller_status, NodeStatus::Cached);

    // 4. Cambio de contrato en callee: caller se invalida y falla con E4006.
    let hir3 = build_hir("m.bld", v3_contract);
    let r4 = verifier.verify_module(&hir3, &mut smg);
    let caller_status_4 = r4
        .nodes
        .iter()
        .find(|n| n.node_id == NodeId::from("caller"))
        .unwrap()
        .status;
    assert_eq!(caller_status_4, NodeStatus::Failed);
    assert!(r4.diagnostics.iter().any(|d| d.code == "E4006"));
}

#[test]
fn builtin_solver_distinguishes_int_and_real_linear_equations() {
    let eq = Term::cmp(
        CmpOp::Eq,
        Term::arith(ArithOp::Mul, Term::Int(2), Term::Var("x".to_string())),
        Term::Int(1),
    );

    let mut int_sorts = BTreeMap::new();
    int_sorts.insert("x".to_string(), Sort::Int);
    assert_eq!(
        BuiltinSolver.check(&SmtQuery::new(int_sorts, eq.clone())),
        SatResult::Unsat
    );

    let mut real_sorts = BTreeMap::new();
    real_sorts.insert("x".to_string(), Sort::Real);
    match BuiltinSolver.check(&SmtQuery::new(real_sorts, eq)) {
        SatResult::Sat(model) => {
            assert_eq!(
                model.get("x"),
                Some(&Value::Real(Rational::new(1, 2).unwrap()))
            );
        }
        other => panic!("se esperaba Sat(1/2), se obtuvo {other:?}"),
    }
}

#[test]
fn smtlib2_emission_and_z3_response_parser() {
    let mut sorts = BTreeMap::new();
    sorts.insert("x".to_string(), Sort::Int);
    sorts.insert("p.entropia".to_string(), Sort::Real);

    let query = SmtQuery::new(
        sorts.clone(),
        Term::cmp(CmpOp::Gt, Term::Var("x".to_string()), Term::Int(0)),
    );
    let script = query.to_smtlib2();
    assert!(
        script.contains("(declare-const |x| Int)"),
        "script: {script}"
    );
    assert!(script.contains("(assert "), "script: {script}");
    assert!(script.contains("(check-sat)"), "script: {script}");

    let sat = parse_z3_response("sat\n((|x| (- 3))\n (|p.entropia| (/ 15.0 2.0)))", &sorts);
    match sat {
        SatResult::Sat(model) => {
            assert_eq!(model.get("x"), Some(&Value::Int(-3)));
            assert_eq!(
                model.get("p.entropia"),
                Some(&Value::Real(Rational::new(15, 2).unwrap()))
            );
        }
        other => panic!("se esperaba Sat, se obtuvo {other:?}"),
    }

    assert_eq!(
        parse_z3_response("unsat\n(error ...)", &sorts),
        SatResult::Unsat
    );
}

#[test]
fn optional_z3_cross_check() {
    let Some(z3) = Z3ProcessSolver::detect() else {
        return;
    };
    let src = "fn dec(x: i32) -> i32 uses(none) requires x > -1000 && x < 1000 ensures result > x { return x - 1; }";
    let hir = build_hir("dec.bld", src);
    let (status, _, diags) =
        Verifier::new(Box::new(z3)).verify_function(&hir, &NodeId::from("dec"));
    assert_eq!(status, NodeStatus::Failed);
    assert!(diags.iter().any(|d| d.code == "E4001"), "diags: {diags:?}");
}

#[test]
fn verifier_version_is_rattle_wp_2() {
    assert_eq!(VERIFIER_VERSION, "rattle-wp-2");
}

#[test]
fn valid_while_counter_with_invariant_and_decreases() {
    let src = r#"
        fn count_to(n: i64) -> i64
            uses(none)
            requires n >= 0
            ensures result == n
        {
            let mut i = 0;
            while i < n
                invariant 0 <= i && i <= n
                decreases n - i
            {
                i = i + 1;
            }
            return i;
        }
    "#;
    let hir = build_hir("count.bld", src);
    let (status, _, diags) = builtin_verifier().verify_function(&hir, &NodeId::from("count_to"));
    assert_eq!(status, NodeStatus::Verified, "diags: {diags:?}");
    assert!(diags.is_empty(), "diags: {diags:?}");
}

#[test]
fn valid_accumulated_sum_while_and_for() {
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

        fn sum_for(n: i64) -> i128
            uses(none)
            requires n >= 0
            ensures result >= n
        {
            let mut acc = n;
            for i in 0..n
                invariant acc >= n
            {
                acc += i;
            }
            return acc;
        }

        fn sum_array(arr: read [i64]) -> i64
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
    "#;
    let hir = build_hir("sum.bld", src);
    for name in ["sum_while", "sum_for", "sum_array"] {
        let (status, _, diags) = builtin_verifier().verify_function(&hir, &NodeId::from(name));
        assert_eq!(status, NodeStatus::Verified, "{name}: {diags:?}");
        assert!(diags.is_empty(), "{name}: {diags:?}");
    }
}

#[test]
fn valid_array_search_find_first_and_contains_with_forall_and_exists() {
    let src = r#"
        fn find_first(arr: read [i64], target: i64) -> i64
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
    "#;
    let hir = build_hir("search.bld", src);
    for name in ["find_first", "contains"] {
        let (status, _, diags) = builtin_verifier().verify_function(&hir, &NodeId::from(name));
        assert_eq!(status, NodeStatus::Verified, "{name}: {diags:?}");
        assert!(diags.is_empty(), "{name}: {diags:?}");
    }
}

#[test]
fn valid_array_literal_mutation_and_short_circuit_bounds() {
    let src = r#"
        fn lit_sum() -> i64
            uses(none)
            ensures result == 60
        {
            let a = [10, 20, 30];
            return a[0] + a[1] + a[2];
        }

        fn write_elem(arr: write [i64], i: i64, v: i64) -> i64
            uses(none)
            requires 0 <= i && i < len(arr)
            ensures result == v
        {
            arr[i] = v;
            return arr[i];
        }

        fn guarded_or(arr: read [i64], i: i64) -> bool
            uses(none)
        {
            return i < 0 || i >= len(arr) || arr[i] >= 0 || arr[i] < 0;
        }
    "#;
    let hir = build_hir("arr_ops.bld", src);
    for name in ["lit_sum", "write_elem", "guarded_or"] {
        let (status, _, diags) = builtin_verifier().verify_function(&hir, &NodeId::from(name));
        assert_eq!(status, NodeStatus::Verified, "{name}: {diags:?}");
        assert!(diags.is_empty(), "{name}: {diags:?}");
    }
}

#[test]
fn false_invariant_at_entry_fails_with_invariant_initiation() {
    let src = r#"
        fn bad_init(n: i64) -> i64
            uses(none)
            requires n >= 0
        {
            let mut i = -1;
            while i < n
                invariant i >= 0
                decreases n - i
            {
                i += 1;
            }
            return i;
        }
    "#;
    let hir = build_hir("bad_init.bld", src);
    let (status, _, diags) = builtin_verifier().verify_function(&hir, &NodeId::from("bad_init"));
    assert_eq!(status, NodeStatus::Failed);
    let d = diags
        .iter()
        .find(|d| d.code == "invariant_initiation")
        .unwrap_or_else(|| panic!("se esperaba invariant_initiation, diags: {diags:?}"));
    let json = d.to_json();
    assert!(json.contains("\"code\":\"invariant_initiation\""), "{json}");
    assert!(json.contains("\"kind\":\"invariant_initiation\""), "{json}");
}

#[test]
fn broken_invariant_in_body_fails_with_invariant_preservation() {
    let src = r#"
        fn bad_pres(n: i64) -> i64
            uses(none)
            requires n >= 0
        {
            let mut i = 0;
            while i < n
                invariant i >= 0 && i <= n
                decreases n - i
            {
                i += 2;
            }
            return i;
        }
    "#;
    let hir = build_hir("bad_pres.bld", src);
    let (status, _, diags) = builtin_verifier().verify_function(&hir, &NodeId::from("bad_pres"));
    assert_eq!(status, NodeStatus::Failed);
    let d = diags
        .iter()
        .find(|d| d.code == "invariant_preservation")
        .unwrap_or_else(|| panic!("se esperaba invariant_preservation, diags: {diags:?}"));
    let json = d.to_json();
    assert!(
        json.contains("\"code\":\"invariant_preservation\""),
        "{json}"
    );
}

#[test]
fn non_decreasing_loop_fails_with_termination_codes() {
    let src_nonneg = r#"
        fn bad_nonneg(n: i64) -> i64
            uses(none)
        {
            let mut i = 0;
            while i < n
                invariant i >= 0
                decreases n - i - 10
            {
                i += 1;
            }
            return i;
        }
    "#;
    let hir1 = build_hir("bad_nn.bld", src_nonneg);
    let (s1, _, d1) = builtin_verifier().verify_function(&hir1, &NodeId::from("bad_nonneg"));
    assert_eq!(s1, NodeStatus::Failed);
    assert!(
        d1.iter().any(|d| d.code == "termination_non_negative"),
        "se esperaba termination_non_negative, diags: {d1:?}"
    );

    let src_dec = r#"
        fn bad_dec(n: i64) -> i64
            uses(none)
            requires n >= 0
        {
            let mut i = 0;
            while i < n
                invariant 0 <= i && i <= n
                decreases n - i
            {
                i = i;
            }
            return i;
        }
    "#;
    let hir2 = build_hir("bad_dec.bld", src_dec);
    let (s2, _, d2) = builtin_verifier().verify_function(&hir2, &NodeId::from("bad_dec"));
    assert_eq!(s2, NodeStatus::Failed);
    assert!(
        d2.iter().any(|d| d.code == "termination_decrease"),
        "se esperaba termination_decrease, diags: {d2:?}"
    );
}

#[test]
fn out_of_bounds_index_fails_with_bounds_check() {
    let src = r#"
        fn oob_loop(arr: read [i64]) -> i64
            uses(none)
        {
            let mut i = 0;
            let mut sum = 0;
            while i <= len(arr)
                invariant 0 <= i && i <= len(arr) + 1
                decreases len(arr) + 1 - i
            {
                sum += arr[i];
                i += 1;
            }
            return sum;
        }
    "#;
    let hir = build_hir("oob.bld", src);
    let (status, _, diags) = builtin_verifier().verify_function(&hir, &NodeId::from("oob_loop"));
    assert_eq!(status, NodeStatus::Failed);
    assert!(
        diags.iter().any(|d| d.code == "bounds_check"),
        "se esperaba bounds_check, diags: {diags:?}"
    );
}

#[test]
fn early_return_inside_loop_cannot_bypass_ensures() {
    let src = r#"
        fn bad_early(n: i64) -> i64
            uses(none)
            requires n >= 0
            ensures result >= 10
        {
            for i in 0..n {
                if i == 0 {
                    return 5;
                }
            }
            return 10;
        }
    "#;
    let hir = build_hir("early.bld", src);
    let (status, _, diags) = builtin_verifier().verify_function(&hir, &NodeId::from("bad_early"));
    assert_eq!(status, NodeStatus::Failed);
    let d = diags
        .iter()
        .find(|d| d.code == "E4001")
        .unwrap_or_else(|| panic!("se esperaba E4001, diags: {diags:?}"));
    assert_eq!(d.kind.as_deref(), Some("postcondition"));
    assert!(d.message.contains("postcondition"));
}

#[test]
fn resolve_callee_shadows_builtin_abs() {
    let src = r#"
        fn abs(x: i64) -> i64
            uses(none)
            ensures result == x + 100
        {
            return x + 100;
        }

        fn caller(y: i64) -> i64
            uses(none)
            requires y == 1
            ensures result == 101
        {
            return abs(y);
        }
    "#;
    let hir = build_hir("shadow.bld", src);
    let (status, _, diags) = builtin_verifier().verify_function(&hir, &NodeId::from("caller"));
    assert_eq!(status, NodeStatus::Verified, "diags: {diags:?}");
}

#[test]
fn smtlib2_emits_arrays_and_quantifiers_and_parses_z3_array_model() {
    let mut sorts = BTreeMap::new();
    sorts.insert("arr".to_string(), Sort::Array(Box::new(Sort::Int)));

    let q_forall = Term::Quantifier {
        kind: QuantifierKind::ForAll,
        var: "k".to_string(),
        start: Box::new(Term::Int(0)),
        end: Box::new(Term::ArrayLen(Box::new(Term::Var("arr".to_string())))),
        body: Box::new(Term::cmp(
            CmpOp::Ge,
            Term::Select(
                Box::new(Term::Var("arr".to_string())),
                Box::new(Term::Var("k".to_string())),
            ),
            Term::Int(0),
        )),
    };
    let query = SmtQuery::new(sorts.clone(), q_forall);
    let smt = query.to_smtlib2();
    assert!(
        smt.contains("(declare-const |arr| (Array Int Int))"),
        "{smt}"
    );
    assert!(smt.contains("(declare-const |arr.len| Int)"), "{smt}");
    assert!(smt.contains("(forall ((|k| Int)) (=> (and (<= 0 |k|) (< |k| |arr.len|)) (>= (select |arr| |k|) 0)))"), "{smt}");

    let q_exists = Term::Quantifier {
        kind: QuantifierKind::Exists,
        var: "k".to_string(),
        start: Box::new(Term::Int(0)),
        end: Box::new(Term::Int(5)),
        body: Box::new(Term::eq(
            Term::Select(
                Box::new(Term::Store(
                    Box::new(Term::Var("arr".to_string())),
                    Box::new(Term::Int(1)),
                    Box::new(Term::Int(42)),
                )),
                Box::new(Term::Var("k".to_string())),
            ),
            Term::Int(42),
        )),
    };
    let smt_ex = q_exists.to_smtlib(&sorts);
    assert!(smt_ex.contains("(exists ((|k| Int)) (and (<= 0 |k|) (< |k| 5) (= (select (store |arr| 1 42) |k|) 42)))"), "{smt_ex}");

    let parsed = parse_z3_response(
        "sat\n((|arr| (store ((as const (Array Int Int)) 0) 1 42))\n (|arr.len| 3))",
        &sorts,
    );
    match parsed {
        SatResult::Sat(model) => {
            assert_eq!(model.get("arr.len"), Some(&Value::Int(3)));
            assert_eq!(model.get("arr@1"), Some(&Value::Int(42)));
        }
        other => panic!("se esperaba Sat, se obtuvo {other:?}"),
    }
}

#[test]
fn valid_loop_array_mutation_with_forall_invariant_and_read_over_write() {
    let src = r#"
        fn zero_all(arr: write [i64])
            uses(none)
            ensures forall k in 0..len(arr) => arr[k] == 0
        {
            for i in 0..len(arr)
                invariant forall k in 0..i => arr[k] == 0
            {
                arr[i] = 0;
            }
        }
    "#;
    let hir = build_hir("zero_all.bld", src);
    let (status, _, diags) = builtin_verifier().verify_function(&hir, &NodeId::from("zero_all"));
    assert_eq!(status, NodeStatus::Verified, "diags: {diags:?}");
    assert!(diags.is_empty(), "diags: {diags:?}");
}

#[test]
fn w4004_only_emitted_for_fn_level_invariant_or_decreases() {
    let src = r#"
        fn fn_level(x: i64) -> i64
            uses(none)
            invariant x >= 0
            decreases x
        {
            return x;
        }
    "#;
    let hir = build_hir("w4004.bld", src);
    let (status, _, diags) = builtin_verifier().verify_function(&hir, &NodeId::from("fn_level"));
    assert_eq!(status, NodeStatus::Verified);
    assert_eq!(
        diags.iter().filter(|d| d.code == "W4004").count(),
        2,
        "diags: {diags:?}"
    );
}

#[test]
fn slice_element_refinement_and_bounded_quantifier_expansion() {
    let src = r#"
        type Pos = i64 where self > 0;
        fn first_pos(arr: read [Pos]) -> i64
            uses(none)
            requires len(arr) > 0
            ensures result > 0
        {
            return arr[0];
        }

        fn lit_forall() -> bool
            uses(none)
            ensures result
        {
            let a = [1, 2, 3];
            return forall k in 0..3 => a[k] > 0;
        }
    "#;
    let hir = build_hir("elem_ref.bld", src);
    for name in ["first_pos", "lit_forall"] {
        let (status, _, diags) = builtin_verifier().verify_function(&hir, &NodeId::from(name));
        assert_eq!(status, NodeStatus::Verified, "{name}: {diags:?}");
        assert!(diags.is_empty(), "{name}: {diags:?}");
    }
}

#[test]
fn array_lit_in_contracts_and_body_do_not_collide() {
    let bad_src = r#"
        fn bad_lit(n: i64) -> i64
            uses(none)
            requires n >= 0 && len([1, 2]) == 2
            ensures result == 99
        {
            let mut i = 0;
            while i < n
                invariant 0 <= i && i <= n
                decreases n - i
            {
                let tmp = [10, 20, 30];
                i += 1;
            }
            let b = [10, 20, 30];
            return b[0];
        }
    "#;
    let hir_bad = build_hir("lit_bad.bld", bad_src);
    let (status_bad, _, diags_bad) =
        builtin_verifier().verify_function(&hir_bad, &NodeId::from("bad_lit"));
    assert_eq!(status_bad, NodeStatus::Failed, "diags: {diags_bad:?}");
    assert!(
        !diags_bad.iter().any(|d| d.code == "W4007"),
        "no debe volverse vacuo: {diags_bad:?}"
    );
    assert!(
        diags_bad.iter().any(|d| d.code == "E4001"),
        "debe fallar E4001: {diags_bad:?}"
    );

    let ok_src = r#"
        fn ok_lit() -> i64
            uses(none)
            requires len([1, 2]) == 2
            ensures len([4, 5]) == 2 && result == 30
        {
            let b = [10, 20, 30];
            return b[2];
        }
    "#;
    let hir_ok = build_hir("lit_ok.bld", ok_src);
    let (status_ok, _, diags_ok) =
        builtin_verifier().verify_function(&hir_ok, &NodeId::from("ok_lit"));
    assert_eq!(status_ok, NodeStatus::Verified, "diags: {diags_ok:?}");
    assert!(diags_ok.is_empty(), "diags: {diags_ok:?}");
}

#[test]
fn loop_mutated_refined_or_narrow_local_does_not_reassume_unproven_bounds() {
    let src = r#"
        type Pos = i64 where self > 0;

        fn bad_pos(n: i64) -> i64
            uses(none)
            requires n >= 0
            ensures result > 0
        {
            let mut x: Pos = 1;
            let mut i = 0;
            while i < n
                invariant 0 <= i && i <= n
                decreases n - i
            {
                x = -99;
                i += 1;
            }
            return x;
        }

        fn bad_u8(n: i64) -> i64
            uses(none)
            requires n >= 0
            ensures result >= 0 && result <= 255
        {
            let mut x: u8 = 0;
            let mut i = 0;
            while i < n
                invariant 0 <= i && i <= n
                decreases n - i
            {
                x = -99;
                i += 1;
            }
            return x;
        }

        fn bad_dead_branch(n: i64) -> i64
            uses(none)
            requires n >= 0
            ensures result > 0
        {
            let mut x: Pos = -99;
            let mut i = 0;
            while i < n
                invariant 0 <= i && i <= n
                decreases n - i
            {
                if false {
                    x = 1;
                }
                i += 1;
            }
            return x;
        }
    "#;
    let hir = build_hir("havoc_soundness.bld", src);
    for name in ["bad_pos", "bad_u8", "bad_dead_branch"] {
        let (status, _, diags) = builtin_verifier().verify_function(&hir, &NodeId::from(name));
        assert_eq!(status, NodeStatus::Failed, "{name}: {diags:?}");
        assert!(
            diags.iter().any(|d| d.code == "E4001"),
            "{name}: se esperaba E4001, diags: {diags:?}"
        );
    }
}

#[test]
fn mutated_for_binding_in_raw_hir_fails_verification() {
    let src = r#"
        fn mutate_for_var(n: i64) -> i64
            uses(none)
            requires n >= 1
        {
            for i in 0..n {
                i = -5;
            }
            return 0;
        }
    "#;
    let parsed = parse("raw_for.bld", src);
    assert!(parsed.is_ok(), "parse: {:?}", parsed.diagnostics);
    let raw_hir = lower_program(&parsed.program).module;
    let (status, _, diags) =
        builtin_verifier().verify_function(&raw_hir, &NodeId::from("mutate_for_var"));
    assert_eq!(status, NodeStatus::Failed, "diags: {diags:?}");
    assert!(
        diags.iter().any(|d| d.code == "invariant_preservation"),
        "se esperaba invariant_preservation, diags: {diags:?}"
    );
}

#[test]
fn multiple_quantified_calls_on_array_literal_terminate_quickly() {
    let src = r#"
        fn find_first(arr: read [i64], target: i64) -> i64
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

        fn caller_many() -> i64
            uses(none)
            ensures result >= -1
        {
            let a = [7, 14, 21, 28, 35];
            let p1 = find_first(a, 21);
            let p2 = find_first(a, 99);
            let c1 = contains(a, 21);
            let c2 = contains(a, 99);
            if c1 && !c2 && p2 == -1 {
                return p1;
            }
            return -1;
        }
    "#;
    let hir = build_hir("many_calls.bld", src);
    let start = std::time::Instant::now();
    let (status, _, diags) = builtin_verifier().verify_function(&hir, &NodeId::from("caller_many"));
    let elapsed = start.elapsed();
    assert!(
        elapsed.as_secs_f64() < 1.0,
        "tardó demasiado: {:?} (diags: {diags:?})",
        elapsed
    );
    assert!(
        matches!(status, NodeStatus::Verified | NodeStatus::Failed),
        "status inesperado: {status:?}, diags: {diags:?}"
    );
    if status == NodeStatus::Failed {
        assert!(
            diags.iter().all(|d| d.code == "E4002"),
            "si falla por presupuesto DNF debe emitir E4002, no falso error: {diags:?}"
        );
    }
}

#[test]
fn handles_struct_enum_match_and_str_without_panics() {
    let src = r#"
        struct Point { x: i64, y: i64 }
        enum Color { Red, Blue }
        enum Event { Ping, Value(i64) }

        fn id_str(s: str) -> str uses(none) {
            return s;
        }

        fn unit_enum_check(c: Color) -> bool
            uses(none)
            ensures c == Color::Red ==> result
        {
            return c == Color::Red;
        }

        fn use_struct_lit() -> i64 uses(none) {
            let p = Point { x: 1, y: 2 };
            return p.x + p.y;
        }

        fn use_match(ev: Event) -> i64 uses(none) {
            return match ev {
                Event::Ping => 0,
                Event::Value(v) => v,
            };
        }
    "#;
    let hir = build_hir("v_new.bld", src);
    let verifier = builtin_verifier();

    let (s_point, _, d_point) = verifier.verify_function(&hir, &NodeId::from("Point"));
    assert_eq!(s_point, NodeStatus::Skipped);
    assert!(d_point.is_empty());

    let (s_event, _, d_event) = verifier.verify_function(&hir, &NodeId::from("Event"));
    assert_eq!(s_event, NodeStatus::Skipped);
    assert!(d_event.is_empty());

    let (s_str, _, d_str) = verifier.verify_function(&hir, &NodeId::from("id_str"));
    assert_eq!(s_str, NodeStatus::Unsupported);
    assert!(d_str.iter().any(|d| d.code == "W4003"));

    let (s_unit, _, d_unit) = verifier.verify_function(&hir, &NodeId::from("unit_enum_check"));
    assert_eq!(s_unit, NodeStatus::Verified, "diags: {d_unit:?}");

    let (s_lit, _, d_lit) = verifier.verify_function(&hir, &NodeId::from("use_struct_lit"));
    assert_eq!(s_lit, NodeStatus::Unsupported);
    assert!(d_lit.iter().any(|d| d.code == "W4003"));

    let (s_match, _, d_match) = verifier.verify_function(&hir, &NodeId::from("use_match"));
    assert_eq!(s_match, NodeStatus::Unsupported);
    assert!(d_match.iter().any(|d| d.code == "W4003"));
}

#[test]
fn handles_arena_blocks_and_arena_builtins_without_panics() {
    let src = r#"
        fn use_local_arena() -> i64 uses(alloc) {
            arena a(1024) {
                let arr = arena_alloc_array(a, 4, 7);
                let s = arena_clone_str(a, "hola");
                return len(s) + arr[0];
            }
        }

        fn build_in_param_arena(a: write Arena, s1: str, s2: str) -> str uses(alloc) {
            return arena_concat_str(a, s1, s2);
        }

        fn loop_containing_arena(n: i64) -> i64
            uses(alloc)
            requires n >= 0
            ensures result >= 0
        {
            let mut acc = 0;
            for i in 0..n {
                arena a {
                    let xs = arena_alloc_array(a, 2, i);
                    acc += xs[0];
                }
            }
            return acc;
        }
    "#;
    let hir = build_hir("v_arena.bld", src);
    let verifier = builtin_verifier();

    for fn_name in [
        "use_local_arena",
        "build_in_param_arena",
        "loop_containing_arena",
    ] {
        let (status, _, diags) = verifier.verify_function(&hir, &NodeId::from(fn_name));
        assert_eq!(status, NodeStatus::Unsupported, "{fn_name}: {diags:?}");
        assert!(
            diags.iter().any(|d| d.code == "W4003"),
            "{fn_name}: {diags:?}"
        );
    }
}
