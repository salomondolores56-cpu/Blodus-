use std::cell::Cell;
use std::collections::BTreeMap;
use std::rc::Rc;

use blodus_ast::{CounterexampleValue, DiagnosticStatus};
use blodus_hir::{lower_and_check, HirModule, NodeId};
use blodus_parser::parse;
use blodus_smg::SemanticGraph;

use crate::rational::Rational;
use crate::solver::{
    parse_z3_response, BuiltinSolver, SatResult, SmtBackend, SmtQuery, Z3ProcessSolver,
};
use crate::term::{ArithOp, CmpOp, Sort, Term, Value};
use crate::{NodeStatus, Verifier, CRATE_NAME};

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
