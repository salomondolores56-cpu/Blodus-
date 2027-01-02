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
fn verifier_version_is_rattle_wp_3() {
    assert_eq!(VERIFIER_VERSION, "rattle-wp-3");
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
    assert_eq!(s_lit, NodeStatus::Verified, "diags: {d_lit:?}");
    assert!(d_lit.is_empty(), "diags: {d_lit:?}");

    let (s_match, _, d_match) = verifier.verify_function(&hir, &NodeId::from("use_match"));
    assert_eq!(s_match, NodeStatus::Verified, "diags: {d_match:?}");
    assert!(d_match.is_empty(), "diags: {d_match:?}");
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

#[test]
fn verifies_nested_structs_literals_mutations_and_loops() {
    let src = r#"
        struct Header {
            id: i64,
            priority: u8,
        }

        struct Order {
            header: Header,
            qty: i64,
            price: i64,
        }

        fn make_order(id: i64, prio: u8, qty: i64, price: i64) -> Order
            uses(none)
            requires qty > 0 && price >= 0
            ensures result.header.id == id && result.header.priority == prio
            ensures result.qty == qty && result.price == price
        {
            return Order {
                header: Header { id: id, priority: prio },
                qty: qty,
                price: price,
            };
        }

        fn bump_order(o: read Order, delta: i64) -> Order
            uses(none)
            requires o.header.id >= 0 && o.header.id <= 1000000
            requires delta >= 0 && o.qty >= 0 && o.qty <= 1000 && delta <= 1000
            ensures result.header.id == o.header.id + 1
            ensures result.qty == o.qty + delta
        {
            let mut copy = o;
            copy.header.id += 1;
            copy.qty = copy.qty + delta;
            return copy;
        }

        fn sum_steps_in_struct(n: i64) -> i64
            uses(none)
            requires n >= 0 && n <= 100
            ensures result == n
        {
            let mut h = Header { id: 0, priority: 5 };
            let mut i = 0;
            while i < n
                invariant 0 <= i && i <= n
                invariant h.id == i && h.priority == 5
                decreases n - i
            {
                h.id += 1;
                i += 1;
            }
            return h.id;
        }

        fn call_with_composite_expr(a: i64) -> i64
            uses(none)
            requires a > 0 && a <= 100
            ensures result == a + 1
        {
            let o = make_order(7, 1, a, 10);
            let o2 = bump_order(o, 1);
            return o2.qty;
        }
    "#;
    let hir = build_hir("structs_m3.bld", src);
    let verifier = builtin_verifier();

    for name in [
        "make_order",
        "bump_order",
        "sum_steps_in_struct",
        "call_with_composite_expr",
    ] {
        let (status, _, diags) = verifier.verify_function(&hir, &NodeId::from(name));
        assert_eq!(status, NodeStatus::Verified, "{name}: {diags:?}");
        assert!(diags.is_empty(), "{name}: {diags:?}");
    }
}

#[test]
fn verifies_payload_enums_and_match_expr_and_blocks() {
    let src = r#"
        enum Mode {
            Idle,
            Active,
        }

        struct Config {
            scale: i64,
            offset: i64,
        }

        enum Event {
            Reset,
            Tick(i64),
            Move(i64, i64),
            Configure(Config),
        }

        fn eval_event(ev: Event, base: i64) -> i64
            uses(none)
            requires base >= 0 && base <= 100
            requires match ev {
                Event::Reset => true,
                Event::Tick(p) => p >= -1000 && p <= 1000,
                Event::Move(dx, dy) => dx >= -1000 && dx <= 1000 && dy >= -1000 && dy <= 1000,
                Event::Configure(cfg) => cfg.scale >= -1000 && cfg.scale <= 1000 && cfg.offset >= -1000 && cfg.offset <= 1000,
            }
            ensures match ev {
                Event::Reset => result == 0,
                Event::Tick(p) => result == base + p,
                Event::Move(dx, dy) => result == base + dx + dy,
                Event::Configure(cfg) => result == cfg.scale + cfg.offset,
            }
        {
            let mult = match ev {
                Event::Reset => 0,
                Event::Tick(p) => base + p,
                Event::Move(dx, dy) => base + dx + dy,
                Event::Configure(cfg) => cfg.scale + cfg.offset,
            };
            return mult;
        }

        fn block_match_mutation(ev: Event, mode: Mode) -> i64
            uses(none)
            requires match ev {
                Event::Reset => true,
                Event::Tick(p) => p >= 0 && p <= 1000,
                Event::Move(dx, dy) => dx >= 0 && dy >= 0 && dx <= 1000 && dy <= 1000,
                Event::Configure(cfg) => cfg.scale >= 0 && cfg.offset >= 0 && cfg.scale <= 1000 && cfg.offset <= 1000,
            }
            ensures result >= 0
        {
            let mut score = 0;
            match ev {
                Event::Reset => {
                    score = 0;
                }
                Event::Tick(p) => {
                    let factor = match mode {
                        Mode::Idle => 1,
                        Mode::Active => 2,
                    };
                    score += p * factor;
                }
                Event::Move(dx, dy) => {
                    score += dx + dy;
                }
                Event::Configure(cfg) => {
                    score = cfg.scale + cfg.offset;
                }
            }
            return score;
        }

        fn pattern_shadowing_no_capture(x: i64, ev: Event) -> i64
            uses(none)
            requires x == 42
            ensures result == 42
        {
            let mut acc = 0;
            match ev {
                Event::Tick(x) => {
                    acc = x;
                }
                _ => {
                    acc = 1;
                }
            }
            let _unused = acc;
            return x;
        }
    "#;
    let hir = build_hir("enum_match_m3.bld", src);
    let verifier = builtin_verifier();

    for name in [
        "eval_event",
        "block_match_mutation",
        "pattern_shadowing_no_capture",
    ] {
        let (status, _, diags) = verifier.verify_function(&hir, &NodeId::from(name));
        assert_eq!(status, NodeStatus::Verified, "{name}: {diags:?}");
        assert!(diags.is_empty(), "{name}: {diags:?}");
    }
}

#[test]
fn verifies_option_result_and_try_operator() {
    let src = r#"
        enum OrderErr {
            ZeroQty,
            TooLarge,
        }

        struct Order {
            qty: i64,
            fee: i64,
        }

        fn check_positive(x: i64) -> Option<i64>
            uses(none)
            ensures x > 0 ==> match result { Some(v) => v == x, None => false }
            ensures x <= 0 ==> match result { Some(_) => false, None => true }
        {
            if x > 0 {
                return Some(x);
            }
            return None;
        }

        fn add_positive(a: i64, b: i64) -> Option<i64>
            uses(none)
            requires a <= 1000 && b <= 1000
            ensures (a > 0 && b > 0) ==> match result { Some(v) => v == a + b, None => false }
            ensures (a <= 0 || b <= 0) ==> match result { Some(_) => false, None => true }
        {
            let va = check_positive(a)?;
            let vb = check_positive(b)?;
            return Some(va + vb);
        }

        fn validate_qty(qty: i64) -> Result<i64, OrderErr>
            uses(none)
            ensures qty <= 0 ==> match result { Ok(_) => false, Err(e) => e == OrderErr::ZeroQty }
            ensures qty > 1000 ==> match result { Ok(_) => false, Err(e) => e == OrderErr::TooLarge }
            ensures (qty > 0 && qty <= 1000) ==> match result { Ok(v) => v == qty && v > 0, Err(_) => false }
        {
            if qty <= 0 {
                return Err(OrderErr::ZeroQty);
            }
            if qty > 1000 {
                return Err(OrderErr::TooLarge);
            }
            return Ok(qty);
        }

        fn settle_order(o: read Order) -> Result<i64, OrderErr>
            uses(none)
            requires o.fee >= 0 && o.fee <= 100
            ensures match result {
                Ok(total) => total >= 10 && total <= 10100 && o.qty > 0 && o.qty <= 1000,
                Err(e) => (e == OrderErr::ZeroQty && o.qty <= 0) || (e == OrderErr::TooLarge && o.qty > 1000),
            }
        {
            let q = validate_qty(o.qty)?;
            return Ok(q * 10 + o.fee);
        }

        fn missing_return_after_try(opt: Option<i64>) -> Option<i64> uses(none) {
            let _v = opt?;
        }

        type SmallU8 = u8 where self <= 100;

        fn bad_ret_bounds_in_option(x: u8) -> Option<SmallU8> uses(none) {
            return Some(x);
        }
    "#;
    let hir = build_hir("opt_res_m3.bld", src);
    let verifier = builtin_verifier();

    for name in [
        "check_positive",
        "add_positive",
        "validate_qty",
        "settle_order",
    ] {
        let (status, _, diags) = verifier.verify_function(&hir, &NodeId::from(name));
        assert_eq!(status, NodeStatus::Verified, "{name}: {diags:?}");
        assert!(diags.is_empty(), "{name}: {diags:?}");
    }

    let (s_mr, _, d_mr) = verifier.verify_function(&hir, &NodeId::from("missing_return_after_try"));
    assert_eq!(s_mr, NodeStatus::Failed);
    assert!(d_mr.iter().any(|d| d.code == "E4008"), "d_mr: {d_mr:?}");

    let (s_u8, _, d_u8) = verifier.verify_function(&hir, &NodeId::from("bad_ret_bounds_in_option"));
    assert_eq!(s_u8, NodeStatus::Failed);
    assert!(d_u8.iter().any(|d| d.code == "E4005"), "d_u8: {d_u8:?}");
}

#[test]
fn failing_struct_match_and_try_contracts_produce_concrete_e4001_counterexamples() {
    let src = r#"
        struct Point {
            x: i64,
            y: i64,
        }

        enum Event {
            Ping,
            Value(i64),
        }

        fn bad_struct_ret(p: Point) -> Point
            uses(none)
            requires p.x >= 0 && p.x <= 10 && p.y == 5
            ensures result.x > 5
        {
            return Point { x: p.x, y: p.y + 1 };
        }

        fn bad_match_arm(ev: Event) -> i64
            uses(none)
            ensures result >= 0
        {
            return match ev {
                Event::Ping => 0,
                Event::Value(v) => v,
            };
        }

        fn bad_try_early(r: Result<i64, i64>) -> Result<i64, i64>
            uses(none)
            requires match r { Ok(v) => v >= 10, Err(e) => e <= -1 }
            ensures match result { Ok(v) => v >= 10, Err(e) => e >= 0 }
        {
            let v = r?;
            return Ok(v);
        }

        fn bad_opt_try(opt: Option<i64>) -> Option<i64>
            uses(none)
            ensures match result { Some(v) => v >= 0, None => false }
        {
            let v = opt?;
            if v < 0 {
                return Some(-v);
            }
            return Some(v);
        }

        fn require_pos_point(p: Point) -> i64
            uses(none)
            requires p.x > 0
            ensures result > 0
        {
            return p.x;
        }

        fn bad_composite_call(a: i64) -> i64 uses(none) {
            return require_pos_point(Point { x: a, y: 0 });
        }
    "#;
    let hir = build_hir("fail_m3.bld", src);
    let verifier = builtin_verifier();

    // 1. Struct return counterexample (`result.x`, `result.y`, JSON output)
    let (s1, _, d1) = verifier.verify_function(&hir, &NodeId::from("bad_struct_ret"));
    assert_eq!(s1, NodeStatus::Failed);
    let err1 = d1.iter().find(|d| d.code == "E4001").expect("E4001");
    let ce1 = err1.counterexample.as_ref().expect("counterexample");
    match ce1.get("p.x") {
        Some(CounterexampleValue::Int(x)) if *x >= 0 && *x <= 5 => {}
        other => panic!("p.x inesperado: {other:?}"),
    }
    assert_eq!(ce1.get("p.x"), ce1.get("result.x"));
    assert_eq!(ce1.get("result.y"), Some(&CounterexampleValue::Int(6)));
    let json1 = err1.to_json();
    assert!(json1.contains("\"code\":\"E4001\""), "{json1}");
    assert!(json1.contains("\"result.x\":"), "{json1}");

    // 2. Match arm counterexample (`ev.tag == 1`, `ev.v1.0 < 0`, `result < 0`)
    let (s2, _, d2) = verifier.verify_function(&hir, &NodeId::from("bad_match_arm"));
    assert_eq!(s2, NodeStatus::Failed);
    let err2 = d2.iter().find(|d| d.code == "E4001").expect("E4001");
    let ce2 = err2.counterexample.as_ref().expect("counterexample");
    assert_eq!(ce2.get("ev.tag"), Some(&CounterexampleValue::Int(1)));
    match (ce2.get("ev.v1.0"), ce2.get("result")) {
        (Some(CounterexampleValue::Int(v)), Some(CounterexampleValue::Int(res)))
            if *v < 0 && res == v => {}
        other => panic!("ce2 inesperado: {other:?}"),
    }

    // 3. Result + `?` early-return counterexample (`r.tag == 1`, `result.tag == 1`, `result.err <= -1`)
    let (s3, _, d3) = verifier.verify_function(&hir, &NodeId::from("bad_try_early"));
    assert_eq!(s3, NodeStatus::Failed);
    let err3 = d3.iter().find(|d| d.code == "E4001").expect("E4001");
    let ce3 = err3.counterexample.as_ref().expect("counterexample");
    assert_eq!(ce3.get("r.tag"), Some(&CounterexampleValue::Int(1)));
    assert_eq!(ce3.get("result.tag"), Some(&CounterexampleValue::Int(1)));
    assert_eq!(ce3.get("result.err"), ce3.get("r.err"));
    match ce3.get("result.err") {
        Some(CounterexampleValue::Int(e)) if *e <= -1 => {}
        other => panic!("result.err inesperado: {other:?}"),
    }
    let json3 = err3.to_json();
    assert!(json3.contains("\"result.tag\":1"), "{json3}");

    // 4. Option + `?` early-return counterexample (`opt.tag == 0`, `result.tag == 0`)
    let (s4, _, d4) = verifier.verify_function(&hir, &NodeId::from("bad_opt_try"));
    assert_eq!(s4, NodeStatus::Failed);
    let err4 = d4.iter().find(|d| d.code == "E4001").expect("E4001");
    let ce4 = err4.counterexample.as_ref().expect("counterexample");
    assert_eq!(ce4.get("opt.tag"), Some(&CounterexampleValue::Int(0)));
    assert_eq!(ce4.get("result.tag"), Some(&CounterexampleValue::Int(0)));

    // 5. Callee with composite `struct` literal failing `requires` (`E4006`)
    let (s5, _, d5) = verifier.verify_function(&hir, &NodeId::from("bad_composite_call"));
    assert_eq!(s5, NodeStatus::Failed);
    assert!(d5.iter().any(|d| d.code == "E4006"), "d5: {d5:?}");
}

#[test]
fn str_and_result_with_str_still_emit_w4003_without_panics() {
    let src = r#"
        struct Named { label: str, code: i64 }

        fn err_str(x: i64) -> Result<i64, str> uses(none) {
            if x < 0 {
                return Err("neg");
            }
            return Ok(x);
        }

        fn make_named(n: Named) -> i64 uses(none) {
            return n.code;
        }
    "#;
    let hir = build_hir("w4003_str.bld", src);
    let verifier = builtin_verifier();

    for name in ["err_str", "make_named"] {
        let (status, _, diags) = verifier.verify_function(&hir, &NodeId::from(name));
        assert_eq!(status, NodeStatus::Unsupported, "{name}: {diags:?}");
        assert!(diags.iter().any(|d| d.code == "W4003"), "{name}: {diags:?}");
    }
}

#[test]
fn smtlib2_snapshot_and_optional_z3_for_struct_enum_match_result() {
    let mut sorts = BTreeMap::new();
    sorts.insert("o.header.id".to_string(), Sort::Int);
    sorts.insert("res.tag".to_string(), Sort::Int);
    sorts.insert("res.ok.x".to_string(), Sort::Int);
    sorts.insert("ev.v1.0".to_string(), Sort::Int);

    let formula = Term::and_all([
        Term::cmp(CmpOp::Ge, Term::Var("res.tag".to_string()), Term::Int(0)),
        Term::cmp(CmpOp::Lt, Term::Var("res.tag".to_string()), Term::Int(2)),
        Term::eq(
            Term::Var("o.header.id".to_string()),
            Term::Ite(
                Box::new(Term::eq(Term::Var("res.tag".to_string()), Term::Int(0))),
                Box::new(Term::Var("res.ok.x".to_string())),
                Box::new(Term::Var("ev.v1.0".to_string())),
            ),
        ),
    ]);
    let query = SmtQuery::new(sorts.clone(), formula);
    let smt = query.to_smtlib2();

    assert!(smt.contains("(declare-const |o.header.id| Int)"), "{smt}");
    assert!(smt.contains("(declare-const |res.tag| Int)"), "{smt}");
    assert!(smt.contains("(declare-const |res.ok.x| Int)"), "{smt}");
    assert!(smt.contains("(declare-const |ev.v1.0| Int)"), "{smt}");
    assert!(
        smt.contains("(ite (= |res.tag| 0) |res.ok.x| |ev.v1.0|)"),
        "{smt}"
    );
    assert!(
        smt.contains("(get-value (|ev.v1.0| |o.header.id| |res.ok.x| |res.tag|))"),
        "{smt}"
    );

    let parsed = parse_z3_response(
        "sat\n((|ev.v1.0| (- 7)) (|o.header.id| 42) (|res.ok.x| 42) (|res.tag| 0))",
        &sorts,
    );
    assert_eq!(
        parsed,
        SatResult::Sat(BTreeMap::from([
            ("ev.v1.0".to_string(), Value::Int(-7)),
            ("o.header.id".to_string(), Value::Int(42)),
            ("res.ok.x".to_string(), Value::Int(42)),
            ("res.tag".to_string(), Value::Int(0)),
        ]))
    );

    let src = r#"
        struct Pair { a: i64, b: i64 }
        fn add_pair(p: Pair) -> Result<i64, i64>
            uses(none)
            requires p.a >= 0 && p.a <= 1000000 && p.b >= 0 && p.b <= 1000000
            ensures match result { Ok(s) => s == p.a + p.b && s >= 0, Err(_) => false }
        {
            return Ok(p.a + p.b);
        }
        fn bad_pair(p: Pair) -> Result<i64, i64>
            uses(none)
            requires p.a >= 0
            ensures match result { Ok(s) => s > 0, Err(_) => true }
        {
            return Ok(p.a);
        }
    "#;
    let hir = build_hir("z3_m3.bld", src);

    let builtin = builtin_verifier();
    let (bs_ok, _, bd_ok) = builtin.verify_function(&hir, &NodeId::from("add_pair"));
    assert_eq!(bs_ok, NodeStatus::Verified, "builtin diags: {bd_ok:?}");
    assert!(bd_ok.is_empty(), "builtin diags: {bd_ok:?}");

    let (bs_bad, _, bd_bad) = builtin.verify_function(&hir, &NodeId::from("bad_pair"));
    assert_eq!(bs_bad, NodeStatus::Failed, "builtin diags: {bd_bad:?}");
    assert!(bd_bad.iter().any(|d| d.code == "E4001"), "{bd_bad:?}");

    let Some(z3) = Z3ProcessSolver::detect() else {
        return;
    };
    let z3_verifier = Verifier::new(Box::new(z3));
    let (s_ok, _, d_ok) = z3_verifier.verify_function(&hir, &NodeId::from("add_pair"));
    assert_eq!(s_ok, NodeStatus::Verified, "z3 diags: {d_ok:?}");

    let (s_bad, _, d_bad) = z3_verifier.verify_function(&hir, &NodeId::from("bad_pair"));
    assert_eq!(s_bad, NodeStatus::Failed, "z3 diags: {d_bad:?}");
    assert!(d_bad.iter().any(|d| d.code == "E4001"), "{d_bad:?}");
}

#[test]
fn unbounded_i64_sum_in_result_and_option_payloads_report_e4005() {
    let src = r#"
        struct Pair { a: i64, b: i64 }

        fn add_pair_unbounded(p: Pair) -> Result<i64, i64>
            uses(none)
            requires p.a >= 0 && p.b >= 0
            ensures match result { Ok(s) => s == p.a + p.b && s >= 0, Err(_) => false }
        {
            return Ok(p.a + p.b);
        }

        fn add_pair_option_unbounded(p: Pair) -> Option<i64>
            uses(none)
            requires p.a >= 0 && p.b >= 0
        {
            return Some(p.a + p.b);
        }
    "#;
    let hir = build_hir("unbounded_pair_e4005.bld", src);
    let builtin = builtin_verifier();

    let (s_res, _, d_res) = builtin.verify_function(&hir, &NodeId::from("add_pair_unbounded"));
    assert_eq!(s_res, NodeStatus::Failed, "diags: {d_res:?}");
    let err_res = d_res
        .iter()
        .find(|d| d.code == "E4005")
        .unwrap_or_else(|| panic!("expected E4005 for add_pair_unbounded, got: {d_res:?}"));
    let ce_res = err_res
        .counterexample
        .as_ref()
        .expect("counterexample for add_pair_unbounded");
    match ce_res.get("result.ok") {
        Some(CounterexampleValue::Str(val)) => {
            let parsed = val.parse::<i128>().expect("i128 overflow string");
            assert!(
                parsed > i64::MAX as i128,
                "expected result.ok > i64::MAX, got {parsed}"
            );
        }
        other => panic!("expected overflowing result.ok counterexample, got: {other:?}"),
    }

    let (s_opt, _, d_opt) =
        builtin.verify_function(&hir, &NodeId::from("add_pair_option_unbounded"));
    assert_eq!(s_opt, NodeStatus::Failed, "diags: {d_opt:?}");
    let err_opt = d_opt
        .iter()
        .find(|d| d.code == "E4005")
        .unwrap_or_else(|| panic!("expected E4005 for add_pair_option_unbounded, got: {d_opt:?}"));
    let ce_opt = err_opt
        .counterexample
        .as_ref()
        .expect("counterexample for add_pair_option_unbounded");
    match ce_opt.get("result.some") {
        Some(CounterexampleValue::Str(val)) => {
            let parsed = val.parse::<i128>().expect("i128 overflow string");
            assert!(
                parsed > i64::MAX as i128,
                "expected result.some > i64::MAX, got {parsed}"
            );
        }
        other => panic!("expected overflowing result.some counterexample, got: {other:?}"),
    }

    if let Some(z3) = Z3ProcessSolver::detect() {
        let z3_verifier = Verifier::new(Box::new(z3));
        let (zs_res, _, zd_res) =
            z3_verifier.verify_function(&hir, &NodeId::from("add_pair_unbounded"));
        assert_eq!(zs_res, NodeStatus::Failed, "z3 diags: {zd_res:?}");
        assert!(zd_res.iter().any(|d| d.code == "E4005"), "{zd_res:?}");
    }
}

struct RecordingBackend {
    inner: BuiltinSolver,
    queries: Rc<std::cell::RefCell<Vec<String>>>,
}

impl RecordingBackend {
    fn new() -> (Self, Rc<std::cell::RefCell<Vec<String>>>) {
        let queries = Rc::new(std::cell::RefCell::new(Vec::new()));
        (
            Self {
                inner: BuiltinSolver,
                queries: Rc::clone(&queries),
            },
            queries,
        )
    }
}

impl SmtBackend for RecordingBackend {
    fn name(&self) -> &'static str {
        "recording-builtin"
    }

    fn check(&self, query: &SmtQuery) -> SatResult {
        self.queries.borrow_mut().push(query.to_smtlib2());
        self.inner.check(query)
    }
}

#[test]
fn m3_1_match_pattern_binding_type_inference() {
    let src = r#"
        struct Pair { a: i64, b: i64 }
        struct Outer { inner: Pair, tag_id: i64 }
        enum Wrap {
            Empty,
            Boxed(Outer),
        }

        fn pick_pair(r: Result<Pair, Pair>) -> Pair
            uses(none)
            ensures match r {
                Ok(p) => result.a == p.a && result.b == p.b,
                Err(q) => result.a == q.a && result.b == q.b,
            }
        {
            return match r {
                Ok(p) => p,
                Err(q) => q,
            };
        }

        fn unwrap_or_false(opt: Option<bool>) -> bool
            uses(none)
            ensures match opt {
                Some(b) => result == b,
                None => !result,
            }
        {
            let res = match opt {
                Some(b) => b,
                None => false,
            };
            return res;
        }

        fn unwrap_f64(r: Result<f64, f64>) -> f64
            uses(none)
            ensures match r {
                Ok(a) => result == a,
                Err(b) => result == b,
            }
        {
            let x = match r {
                Ok(a) => a,
                Err(b) => b,
            };
            return x;
        }

        fn extract_nested_pair(w: Wrap) -> Pair
            uses(none)
            ensures match w {
                Wrap::Empty => result.a == 0 && result.b == 0,
                Wrap::Boxed(o) => result.a == o.inner.a && result.b == o.inner.b,
            }
        {
            let p = match w {
                Wrap::Empty => Pair { a: 0, b: 0 },
                Wrap::Boxed(o) => o.inner,
            };
            return p;
        }
    "#;
    let hir = build_hir("m3_1_match.bld", src);

    let (backend, queries) = RecordingBackend::new();
    let verifier = Verifier::new(Box::new(backend));

    for name in [
        "pick_pair",
        "unwrap_or_false",
        "unwrap_f64",
        "extract_nested_pair",
    ] {
        let (status, _, diags) = verifier.verify_function(&hir, &NodeId::from(name));
        assert_eq!(status, NodeStatus::Verified, "{name}: {diags:?}");
        assert!(diags.is_empty(), "{name}: {diags:?}");
    }

    let all_smt = queries.borrow().join("\n");
    assert!(
        all_smt.contains("(declare-const |res| Bool)"),
        "expected Bool sort for `res`, got:\n{all_smt}"
    );
    assert!(
        !all_smt.contains("(declare-const |res| Int)"),
        "unexpected Int sort for `res`:\n{all_smt}"
    );
    assert!(
        all_smt.contains("(declare-const |x| Real)"),
        "expected Real sort for `x`, got:\n{all_smt}"
    );
    assert!(
        !all_smt.contains("(declare-const |x| Int)"),
        "unexpected Int sort for `x`:\n{all_smt}"
    );
}

#[test]
fn bug_1_wp_for_freezes_mutated_struct_bound() {
    let src = r#"
        struct Point { x: i64, y: i64 }

        fn wp_for_soundness_bug(n: i64) -> Point
            uses(none)
            requires n == 4
            ensures result.x < 4
        {
            let mut p = Point { x: 0, y: n };
            for i in 0..p.y
                invariant p.x == i && p.y == n - i
                decreases n - i
            {
                p = Point { x: p.x + 1, y: p.y - 1 };
            }
            return p;
        }

        fn wp_for_frozen_bound_valid(n: i64) -> Point
            uses(none)
            requires n == 4
            ensures result.x == 4
        {
            let mut p = Point { x: 0, y: n };
            for i in 0..p.y
                invariant p.x == i && p.y == n - i
                decreases n - i
            {
                p = Point { x: p.x + 1, y: p.y - 1 };
            }
            return p;
        }
    "#;
    let hir = build_hir("bug1_wp_for.bld", src);
    let verifier = builtin_verifier();

    let (s_bad, _, d_bad) = verifier.verify_function(&hir, &NodeId::from("wp_for_soundness_bug"));
    assert_eq!(s_bad, NodeStatus::Failed, "diags: {d_bad:?}");
    let err = d_bad.iter().find(|d| d.code == "E4001").expect("E4001");
    let ce = err.counterexample.as_ref().expect("counterexample");
    assert_eq!(ce.get("result.x"), Some(&CounterexampleValue::Int(4)));

    let (s_ok, _, d_ok) =
        verifier.verify_function(&hir, &NodeId::from("wp_for_frozen_bound_valid"));
    assert_eq!(s_ok, NodeStatus::Verified, "diags: {d_ok:?}");
    assert!(d_ok.is_empty(), "diags: {d_ok:?}");
}

#[test]
fn bug_2_unit_enum_preregisters_all_declared_variants() {
    let src = r#"
        enum Color { Red, Green, Blue }
        enum OrderErr { ZeroQty, TooLarge }

        fn unsound_unmentioned_enum_variant(c: Color) -> i64
            uses(none)
            requires c != Color::Red
            ensures result == 1
        {
            if c == Color::Green {
                return 1;
            }
            return 0;
        }

        fn call_with_blue() -> i64
            uses(none)
            ensures result == 1
        {
            return unsound_unmentioned_enum_variant(Color::Blue);
        }

        fn produce_order_err(qty: i64) -> Result<i64, OrderErr>
            uses(none)
            ensures qty <= 0 ==> match result {
                Ok(_) => false,
                Err(e) => e == OrderErr::ZeroQty || e != OrderErr::ZeroQty,
            }
        {
            if qty <= 0 {
                return Err(OrderErr::ZeroQty);
            }
            if qty > 100 {
                return Err(OrderErr::TooLarge);
            }
            return Ok(qty);
        }

        fn caller_assumes_only_zero_qty(q: i64) -> bool
            uses(none)
            requires q > 0
            ensures result
        {
            let r = produce_order_err(q);
            return match r {
                Ok(_) => true,
                Err(e) => e == OrderErr::ZeroQty,
            };
        }

        fn symbolic_enum_lazy_still_works(a: Accion) -> i64
            uses(none)
            requires a == Accion::Aislar || a == Accion::Permitir
            ensures result >= 0
        {
            if a == Accion::Aislar {
                return 1;
            }
            return 0;
        }
    "#;
    let hir = build_hir("bug2_enum.bld", src);
    let (backend, queries) = RecordingBackend::new();
    let verifier = Verifier::new(Box::new(backend));

    let (s1, _, d1) =
        verifier.verify_function(&hir, &NodeId::from("unsound_unmentioned_enum_variant"));
    assert_eq!(s1, NodeStatus::Failed, "diags: {d1:?}");
    let err1 = d1.iter().find(|d| d.code == "E4001").expect("E4001");
    let ce1 = err1.counterexample.as_ref().expect("counterexample");
    assert_eq!(
        ce1.get("c"),
        Some(&CounterexampleValue::Str("Color::Blue".to_string()))
    );
    assert_eq!(ce1.get("result"), Some(&CounterexampleValue::Int(0)));

    let (s2, _, d2) = verifier.verify_function(&hir, &NodeId::from("call_with_blue"));
    assert_eq!(s2, NodeStatus::Verified, "diags: {d2:?}");

    queries.borrow_mut().clear();
    let (s3, _, d3) = verifier.verify_function(&hir, &NodeId::from("caller_assumes_only_zero_qty"));
    assert_eq!(
        s3,
        NodeStatus::Failed,
        "diags: {d3:?}, queries:\n{}",
        queries.borrow().join("\n---\n")
    );
    assert!(d3.iter().any(|d| d.code == "E4001"), "diags: {d3:?}");

    let (s4, _, d4) =
        verifier.verify_function(&hir, &NodeId::from("symbolic_enum_lazy_still_works"));
    assert_eq!(s4, NodeStatus::Verified, "diags: {d4:?}");
}

#[test]
fn bug_3_combine_match_arm_values_preserves_bool_real_sorts_in_smtlib2() {
    let src = r#"
        fn contract_match_opt_bool(flag: bool) -> bool
            uses(none)
            ensures match (match flag { true => Some(true), false => None }) {
                Some(b) => b == result,
                None => !result,
            }
        {
            return flag;
        }

        fn contract_match_res_bool(flag: bool) -> bool
            uses(none)
            ensures match (match flag { true => Ok(true), false => Err(1) }) {
                Ok(b) => b == result,
                Err(e) => !result && e == 1,
            }
        {
            return flag;
        }

        fn contract_match_opt_real(flag: bool) -> f64
            uses(none)
            ensures match (match flag { true => Some(1.5), false => None }) {
                Some(v) => result == v,
                None => result == 0.0,
            }
        {
            if flag {
                return 1.5;
            }
            return 0.0;
        }
    "#;
    let hir = build_hir("bug3_match_sorts.bld", src);
    let (backend, queries) = RecordingBackend::new();
    let verifier = Verifier::new(Box::new(backend));

    for name in [
        "contract_match_opt_bool",
        "contract_match_res_bool",
        "contract_match_opt_real",
    ] {
        let (status, _, diags) = verifier.verify_function(&hir, &NodeId::from(name));
        assert_eq!(status, NodeStatus::Verified, "{name}: {diags:?}");
        assert!(diags.is_empty(), "{name}: {diags:?}");
    }

    let all_smt = queries.borrow().join("\n");
    assert!(
        all_smt.contains("(ite |flag| true false)"),
        "expected well-sorted Bool ite, got:\n{all_smt}"
    );
    assert!(
        !all_smt.contains("(ite |flag| true 0)"),
        "found ill-sorted (ite |flag| true 0) in SMT-LIB2:\n{all_smt}"
    );
    assert!(
        all_smt.contains(" 0.0)") || all_smt.contains("(/ 0 1)"),
        "expected Real default term in SMT-LIB2:\n{all_smt}"
    );
}

#[test]
fn bug_4_callee_array_lit_propagates_sort_and_len_to_caller_smtlib2() {
    let src = r#"
        fn get_from_lit_dyn(i: i64) -> i64
            uses(none)
            requires i >= 0 && i < 2
            ensures result == [10, 20][i]
        {
            let arr = [10, 20];
            return arr[i];
        }

        fn call_get_from_lit_dyn(idx: i64) -> i64
            uses(none)
            requires idx >= 0 && idx < 2
            ensures result == 10 || result == 20
        {
            return get_from_lit_dyn(idx);
        }

        fn callee_req_and_ens_lits(i: i64) -> bool
            uses(none)
            requires i >= 0 && i < len([10, 20])
            ensures result == [true, false][i]
        {
            let arr = [true, false];
            return arr[i];
        }

        fn caller_req_and_ens_lits(idx: i64) -> bool
            uses(none)
            requires idx == 0
            ensures result
        {
            return callee_req_and_ens_lits(idx);
        }
    "#;
    let hir = build_hir("bug4_arr_lit.bld", src);
    let (backend, queries) = RecordingBackend::new();
    let verifier = Verifier::new(Box::new(backend));

    for name in [
        "get_from_lit_dyn",
        "call_get_from_lit_dyn",
        "callee_req_and_ens_lits",
        "caller_req_and_ens_lits",
    ] {
        let (status, _, diags) = verifier.verify_function(&hir, &NodeId::from(name));
        assert_eq!(status, NodeStatus::Verified, "{name}: {diags:?}");
        assert!(diags.is_empty(), "{name}: {diags:?}");
    }

    let caller_queries: Vec<String> = queries
        .borrow()
        .iter()
        .filter(|q| q.contains("call#0#get_from_lit_dyn"))
        .cloned()
        .collect();
    assert!(
        !caller_queries.is_empty(),
        "expected call#0#get_from_lit_dyn query"
    );
    for q in &caller_queries {
        assert!(
            q.contains("(declare-const |arr#lit#0| (Array Int Int))"),
            "expected Array Int Int declaration, got:\n{q}"
        );
        assert!(
            !q.contains("(declare-const |arr#lit#0| Int)"),
            "unexpected Int declaration for arr#lit#0:\n{q}"
        );
        assert!(
            q.contains("(= |arr#lit#0.len| 2)"),
            "expected ArrayLen constraint for arr#lit#0, got:\n{q}"
        );
    }

    let bool_caller_queries: Vec<String> = queries
        .borrow()
        .iter()
        .filter(|q| q.contains("call#0#callee_req_and_ens_lits"))
        .cloned()
        .collect();
    assert!(!bool_caller_queries.is_empty());
    for q in &bool_caller_queries {
        assert!(
            q.contains("(Array Int Bool)"),
            "expected Array Int Bool declaration, got:\n{q}"
        );
    }
}

#[test]
fn bug_5_none_and_err_try_with_composite_target_no_w4003() {
    let src = r#"
        struct Point { x: i64, y: i64 }
        enum MyErr { Fail }

        fn bug_b_none_try_struct() -> Option<Point>
            uses(none)
            ensures match result { Some(_) => false, None => true }
        {
            let p: Point = None?;
            return Some(Point { x: p.x, y: p.y });
        }

        fn err_try_struct() -> Result<Point, MyErr>
            uses(none)
            ensures match result { Ok(_) => false, Err(e) => e == MyErr::Fail }
        {
            let p: Point = Err(MyErr::Fail)?;
            return Ok(Point { x: p.x, y: p.y });
        }

        fn none_try_bool() -> Option<bool>
            uses(none)
            ensures match result { Some(_) => false, None => true }
        {
            let b: bool = None?;
            return Some(b);
        }
    "#;
    let hir = build_hir("bug5_try_composite.bld", src);
    let (backend, queries) = RecordingBackend::new();
    let verifier = Verifier::new(Box::new(backend));

    for name in ["bug_b_none_try_struct", "err_try_struct", "none_try_bool"] {
        let (status, _, diags) = verifier.verify_function(&hir, &NodeId::from(name));
        assert_eq!(status, NodeStatus::Verified, "{name}: {diags:?}");
        assert!(diags.is_empty(), "{name}: {diags:?}");
    }

    let all_smt = queries.borrow().join("\n");
    assert!(
        all_smt.contains("(declare-const |result.some| Bool)"),
        "expected Bool sort for result.some, got:\n{all_smt}"
    );
}

#[test]
fn bug_6_refine_partial_local_type_traverses_nested_blocks() {
    let src = r#"
        struct Point { x: i64, y: i64 }
        enum Mode { A, B }

        fn bug_c_partial_local_if(flag: bool) -> i64
            uses(none)
            ensures flag ==> result == 3
            ensures !flag ==> result == 0
        {
            let mut opt = None;
            if flag {
                opt = Some(Point { x: 1, y: 2 });
            }
            return match opt {
                Some(p) => p.x + p.y,
                None => 0,
            };
        }

        fn partial_local_match_block(m: Mode) -> i64
            uses(none)
            ensures m == Mode::A ==> result == 10
            ensures m == Mode::B ==> result == 0
        {
            let mut opt = None;
            match m {
                Mode::A => {
                    opt = Some(Point { x: 4, y: 6 });
                }
                Mode::B => {}
            }
            return match opt {
                Some(p) => p.x + p.y,
                None => 0,
            };
        }

        fn partial_local_for(flag: bool) -> i64
            uses(none)
            ensures flag ==> result == 5
            ensures !flag ==> result == 0
        {
            let mut opt = None;
            if flag {
                for i in 0..1
                    invariant i == 0 ==> match opt { Some(_) => false, None => true }
                    invariant i == 1 ==> match opt { Some(p) => p.x == 2 && p.y == 3, None => false }
                {
                    opt = Some(Point { x: i + 2, y: 3 });
                }
            }
            return match opt {
                Some(p) => p.x + p.y,
                None => 0,
            };
        }

        fn partial_local_while(flag: bool) -> i64
            uses(none)
            ensures flag ==> result == 7
            ensures !flag ==> result == 0
        {
            let mut opt = None;
            let mut k = 0;
            while k < 1
                invariant k >= 0 && k <= 1
                invariant (k == 0 || !flag) ==> match opt { Some(_) => false, None => true }
                invariant (k == 1 && flag) ==> match opt { Some(p) => p.x == 3 && p.y == 4, None => false }
                decreases 1 - k
            {
                if flag {
                    opt = Some(Point { x: 3, y: 4 });
                }
                k += 1;
            }
            return match opt {
                Some(p) => p.x + p.y,
                None => 0,
            };
        }
    "#;
    let hir = build_hir("bug6_partial_local.bld", src);
    let verifier = builtin_verifier();

    for name in [
        "bug_c_partial_local_if",
        "partial_local_match_block",
        "partial_local_for",
        "partial_local_while",
    ] {
        let (status, _, diags) = verifier.verify_function(&hir, &NodeId::from(name));
        assert_eq!(status, NodeStatus::Verified, "{name}: {diags:?}");
        assert!(diags.is_empty(), "{name}: {diags:?}");
    }

    // Verify directly that `refine_partial_local_type` stops on a shadowing `let` inside a block.
    let shadow_src = r#"
        struct Point { x: i64, y: i64 }
        fn shadow_stop(flag: bool) -> i64 uses(none) {
            let mut opt = None;
            if flag {
                let mut opt = None;
                opt = Some(Point { x: 1, y: 2 });
                let _ = match opt { Some(p) => p.x, None => 0 };
            }
            if !flag {
                opt = Some(42);
            }
            return match opt { Some(v) => v, None => 0 };
        }
    "#;
    let shadow_hir = build_hir("bug6_shadow.bld", shadow_src);
    let func = match &shadow_hir.get(&NodeId::from("shadow_stop")).unwrap().kind {
        blodus_hir::HirNodeKind::Function(f) => f,
        _ => unreachable!(),
    };
    let mut enums = crate::encode::EnumTable::default();
    let mut sorts = BTreeMap::new();
    let ectx = crate::encode::EncodeCtx::new(&shadow_hir, None, &mut enums, &mut sorts);
    let refined = crate::encode::refine_partial_local_type(
        "opt",
        crate::encode::ResolvedType::Option(Box::new(crate::encode::ResolvedType::Unknown)),
        &func.body.stmts[1..],
        &ectx,
    )
    .expect("refine_partial_local_type");
    assert!(
        matches!(
            &refined,
            crate::encode::ResolvedType::Option(inner)
                if matches!(inner.as_ref(), crate::encode::ResolvedType::Scalar { sort: Sort::Int, .. })
        ),
        "expected shadowing `let opt` in `if flag` to be skipped and outer `opt` refined to Option<Int>, got: {refined:?}"
    );
}
