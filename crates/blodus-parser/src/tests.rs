use blodus_ast::*;

use crate::{parse, CRATE_NAME};

#[test]
fn identifies_crate() {
    assert_eq!(CRATE_NAME, "blodus-parser");
}

// -----------------------------------------------------------------------------
// Pruebas de parseo válido (11)
// -----------------------------------------------------------------------------

#[test]
fn parses_minimal_fn_with_uses_none_and_return() {
    let src = r#"
        fn sumar(a: i32, b: i32) -> i32
            uses(none)
        {
            return a + b;
        }
    "#;
    let res = parse("sumar.bld", src);
    assert!(res.is_ok(), "diagnósticos: {:?}", res.diagnostics);
    assert_eq!(res.program.items.len(), 1);
    match &res.program.items[0] {
        Item::Fn(f) => {
            assert_eq!(f.name, "sumar");
            assert_eq!(f.params.len(), 2);
            assert_eq!(f.return_type.as_ref().unwrap().name, "i32");
            assert_eq!(f.effects.effects, Effects::None);
            assert!(f.contracts.is_empty());
            assert_eq!(f.body.stmts.len(), 1);
        }
        other => panic!("se esperaba Fn, se obtuvo {other:?}"),
    }
}

#[test]
fn parses_fn_with_multiple_effects_and_all_contract_clauses() {
    let src = r#"
        fn transferir(monto: u64, n: u32) -> bool
            uses(net, mem_alloc, disk)
            requires monto > 0
            ensures result == true
            invariant n >= 0
            decreases n
        {
            return true;
        }
    "#;
    let res = parse("contratos.bld", src);
    assert!(res.is_ok(), "diagnósticos: {:?}", res.diagnostics);
    match &res.program.items[0] {
        Item::Fn(f) => {
            assert_eq!(
                f.effects.effects,
                Effects::List(vec![
                    "net".to_string(),
                    "mem_alloc".to_string(),
                    "disk".to_string(),
                ])
            );
            let kinds: Vec<_> = f.contracts.iter().map(|c| c.kind).collect();
            assert_eq!(
                kinds,
                vec![
                    ContractKind::Requires,
                    ContractKind::Ensures,
                    ContractKind::Invariant,
                    ContractKind::Decreases,
                ]
            );
        }
        other => panic!("se esperaba Fn, se obtuvo {other:?}"),
    }
}

#[test]
fn parses_refined_type_alias() {
    let src = "type Porcentaje = u8 where self <= 100;";
    let res = parse("tipos.bld", src);
    assert!(res.is_ok(), "diagnósticos: {:?}", res.diagnostics);
    match &res.program.items[0] {
        Item::Type(t) => {
            assert_eq!(t.name, "Porcentaje");
            assert_eq!(t.base_type, BaseType::Named("u8".to_string()));
            assert!(t.refinement.is_some());
        }
        other => panic!("se esperaba Type, se obtuvo {other:?}"),
    }
}

#[test]
fn parses_struct_type_with_refined_fields() {
    let src = r#"
        type Paquete = struct {
            origen_ip: u128,
            entropia: f32 where self >= 0.0 && self <= 8.0,
            tamanio: u16
        };
    "#;
    let res = parse("paquete.bld", src);
    assert!(res.is_ok(), "diagnósticos: {:?}", res.diagnostics);
    match &res.program.items[0] {
        Item::Type(t) => {
            assert_eq!(t.name, "Paquete");
            match &t.base_type {
                BaseType::Struct(fields) => {
                    assert_eq!(fields.len(), 3);
                    assert!(fields[1].ty.refinement.is_some());
                    assert!(fields[0].ty.refinement.is_none());
                }
                other => panic!("se esperaba BaseType::Struct, se obtuvo {other:?}"),
            }
        }
        other => panic!("se esperaba Type, se obtuvo {other:?}"),
    }
}

#[test]
fn parses_components_with_plain_and_refined_fields() {
    let src = r#"
        component Posicion { x: f32, y: f32 }
        component Energia { valor: f32 where self >= 0.0 }
    "#;
    let res = parse("comp.bld", src);
    assert!(res.is_ok(), "diagnósticos: {:?}", res.diagnostics);
    assert_eq!(res.program.items.len(), 2);
    match &res.program.items[1] {
        Item::Component(c) => {
            assert_eq!(c.name, "Energia");
            assert_eq!(c.fields.len(), 1);
            assert!(c.fields[0].ty.refinement.is_some());
        }
        other => panic!("se esperaba Component, se obtuvo {other:?}"),
    }
}

#[test]
fn parses_reference_example_a_simulation_system() {
    let src = r#"
        // Definición de componentes en memoria contigua (SoA automático)
        component Posicion { x: f32, y: f32 }
        component Velocidad { vx: f32, vy: f32 }
        component Energia { valor: f32 where self >= 0.0 }

        // Sistema puro, determinista y paralelizable por el compilador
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
    let res = parse("sim.bld", src);
    assert!(res.is_ok(), "diagnósticos: {:?}", res.diagnostics);
    assert_eq!(res.program.items.len(), 4);
    match &res.program.items[3] {
        Item::System(s) => {
            assert_eq!(s.name, "actualizar_unidades");
            assert_eq!(s.params.len(), 1);
            assert_eq!(s.query.len(), 3);
            assert_eq!(s.query[0].access, AccessMode::Write);
            assert_eq!(s.query[1].access, AccessMode::Read);
            assert_eq!(s.query[2].component, "Energia");
            assert_eq!(s.effects.effects, Effects::None);
            assert_eq!(s.contracts.len(), 1);
            assert!(matches!(
                s.contracts[0].expr.kind,
                ExprKind::Quantifier {
                    kind: QuantifierKind::ForAll,
                    ..
                }
            ));
            assert!(matches!(s.body.stmts[0].kind, StmtKind::ParallelFor { .. }));
        }
        other => panic!("se esperaba System, se obtuvo {other:?}"),
    }
}

#[test]
fn parses_system_with_zero_regular_params() {
    let src = r#"
        system tick(query: [read Posicion])
            uses(none)
        {
        }
    "#;
    let res = parse("tick.bld", src);
    assert!(res.is_ok(), "diagnósticos: {:?}", res.diagnostics);
    match &res.program.items[0] {
        Item::System(s) => {
            assert_eq!(s.name, "tick");
            assert!(s.params.is_empty());
            assert_eq!(s.query.len(), 1);
        }
        other => panic!("se esperaba System, se obtuvo {other:?}"),
    }
}

#[test]
fn parses_reference_example_b_hot_module() {
    let src = r#"
        // Módulo marcado como actualizable en caliente (RCU)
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
    let res = parse("defensa.bld", src);
    assert!(res.is_ok(), "diagnósticos: {:?}", res.diagnostics);
    match &res.program.items[0] {
        Item::HotModule(m) => {
            assert_eq!(m.name, "filtro_trafico");
            assert_eq!(m.items.len(), 2);
            match &m.items[1] {
                Item::Fn(f) => {
                    assert_eq!(f.name, "evaluar_amenaza");
                    assert_eq!(f.params[0].ty.access, Some(AccessMode::Read));
                    assert_eq!(f.contracts.len(), 2);
                    assert!(matches!(
                        f.contracts[1].expr.kind,
                        ExprKind::Binary {
                            op: BinaryOp::Implies,
                            ..
                        }
                    ));
                }
                other => panic!("se esperaba Fn en hot_module, se obtuvo {other:?}"),
            }
        }
        other => panic!("se esperaba HotModule, se obtuvo {other:?}"),
    }
}

#[test]
fn parses_all_statement_forms() {
    let src = r#"
        fn demo() uses(none) {
            let a = 1;
            let mut b: i32 = 2;
            b = a + 3;
            b += 1;
            b -= 1;
            b *= 2;
            b /= 2;
            if b > 5 {
                foo(b);
            } else if b == 5 {
                return;
            } else {
                bar();
            }
        }
    "#;
    let res = parse("stmts.bld", src);
    assert!(res.is_ok(), "diagnósticos: {:?}", res.diagnostics);
    match &res.program.items[0] {
        Item::Fn(f) => {
            assert_eq!(f.body.stmts.len(), 8);
            assert!(matches!(
                f.body.stmts[0].kind,
                StmtKind::Let { mutable: false, .. }
            ));
            assert!(matches!(
                f.body.stmts[1].kind,
                StmtKind::Let {
                    mutable: true,
                    ty: Some(_),
                    ..
                }
            ));
            assert!(matches!(
                f.body.stmts[2].kind,
                StmtKind::Assign {
                    op: AssignOp::Assign,
                    ..
                }
            ));
            assert!(matches!(
                f.body.stmts[3].kind,
                StmtKind::Assign {
                    op: AssignOp::AddAssign,
                    ..
                }
            ));
            assert!(matches!(
                f.body.stmts[4].kind,
                StmtKind::Assign {
                    op: AssignOp::SubAssign,
                    ..
                }
            ));
            assert!(matches!(
                f.body.stmts[5].kind,
                StmtKind::Assign {
                    op: AssignOp::MulAssign,
                    ..
                }
            ));
            assert!(matches!(
                f.body.stmts[6].kind,
                StmtKind::Assign {
                    op: AssignOp::DivAssign,
                    ..
                }
            ));
            assert!(matches!(
                f.body.stmts[7].kind,
                StmtKind::If {
                    else_branch: Some(ElseBranch::If(_)),
                    ..
                }
            ));
        }
        other => panic!("se esperaba Fn, se obtuvo {other:?}"),
    }
}

#[test]
fn respects_operator_precedence_and_right_associative_implies() {
    let src = r#"
        fn prec(a: bool, b: bool, c: bool)
            uses(none)
            requires a ==> b ==> c
            ensures 1 + 2 * 3 == 7 && !false
        {
        }
    "#;
    let res = parse("prec.bld", src);
    assert!(res.is_ok(), "diagnósticos: {:?}", res.diagnostics);
    let Item::Fn(f) = &res.program.items[0] else {
        panic!("se esperaba Fn");
    };

    // a ==> (b ==> c)
    match &f.contracts[0].expr.kind {
        ExprKind::Binary {
            op: BinaryOp::Implies,
            right,
            ..
        } => {
            assert!(matches!(
                right.kind,
                ExprKind::Binary {
                    op: BinaryOp::Implies,
                    ..
                }
            ));
        }
        other => panic!("se esperaba Implies asociativo por derecha, se obtuvo {other:?}"),
    }

    // (1 + (2 * 3)) == 7 && (!false)
    match &f.contracts[1].expr.kind {
        ExprKind::Binary {
            op: BinaryOp::And,
            left,
            right,
        } => {
            assert!(matches!(
                left.kind,
                ExprKind::Binary {
                    op: BinaryOp::Eq,
                    ..
                }
            ));
            assert!(matches!(
                right.kind,
                ExprKind::Unary {
                    op: UnaryOp::Not,
                    ..
                }
            ));
        }
        other => panic!("se esperaba And en raíz, se obtuvo {other:?}"),
    }
}

#[test]
fn parses_interleaved_line_and_block_comments() {
    let src = r#"
        /* encabezado */
        component A { x: /* campo */ f32 }
        // separación
        fn f() /* efectos */ uses(none) {
            /* vacío */
        }
    "#;
    let res = parse("comments.bld", src);
    assert!(res.is_ok(), "diagnósticos: {:?}", res.diagnostics);
    assert_eq!(res.program.items.len(), 2);
}

// -----------------------------------------------------------------------------
// Pruebas de parseo inválido y recuperación de errores (9)
// -----------------------------------------------------------------------------

#[test]
fn reports_missing_uses_clause() {
    let src = "fn sin_efectos() { return; }";
    let res = parse("no_uses.bld", src);
    assert!(!res.is_ok());
    assert!(res.diagnostics.iter().any(|d| d.code == "E2002"));
}

#[test]
fn reports_none_combined_with_other_effect() {
    let src = "fn invalido() uses(none, net) {}";
    let res = parse("uses_mix.bld", src);
    assert!(!res.is_ok());
    assert!(res.diagnostics.iter().any(|d| d.code == "E2003"));
}

#[test]
fn reports_missing_semicolon_in_type_decl() {
    let src = "type Edad = u8 where self <= 150";
    let res = parse("no_semi.bld", src);
    assert!(!res.is_ok());
    assert!(res
        .diagnostics
        .iter()
        .any(|d| d.phase == DiagnosticPhase::Parser));
}

#[test]
fn reports_missing_query_in_system() {
    let src = "system sin_query(dt: f32) uses(none) {}";
    let res = parse("no_query.bld", src);
    assert!(!res.is_ok());
    assert!(res.diagnostics.iter().any(|d| d.code == "E2005"));
}

#[test]
fn reports_invalid_query_access_mode() {
    let src = "system mal(query: [mut Posicion]) uses(none) {}";
    let res = parse("bad_query.bld", src);
    assert!(!res.is_ok());
    assert!(res
        .diagnostics
        .iter()
        .any(|d| d.phase == DiagnosticPhase::Parser && d.message.contains("read")));
}

#[test]
fn reports_unclosed_block_without_hanging() {
    let src = "fn abierta() uses(none) { let x = 1;";
    let res = parse("unclosed.bld", src);
    assert!(!res.is_ok());
    assert!(res
        .diagnostics
        .iter()
        .any(|d| d.phase == DiagnosticPhase::Parser && d.message.contains("'}'")));
}

#[test]
fn reports_invalid_assignment_target() {
    let src = "fn bad_assign() uses(none) { 1 + 2 = 3; }";
    let res = parse("bad_assign.bld", src);
    assert!(!res.is_ok());
    assert!(res.diagnostics.iter().any(|d| d.code == "E2004"));
}

#[test]
fn recovers_and_parses_subsequent_valid_item() {
    let src = r#"
        fn rota( uses(none) { @ }
        component Recuperado { v: i32 }
    "#;
    let res = parse("recover.bld", src);
    assert!(!res.is_ok());
    assert!(res
        .program
        .items
        .iter()
        .any(|item| matches!(item, Item::Component(c) if c.name == "Recuperado")));
}

#[test]
fn emits_structured_json_diagnostic_with_qualified_node_id() {
    let src = r#"
        hot_module filtro_trafico {
            fn evaluar_amenaza()
                uses(none)
            {
                let x = ;
            }
        }
    "#;
    let res = parse("src/defensa.bld", src);
    assert!(!res.is_ok());
    let json = res.diagnostics[0].to_json();
    assert!(json.contains("\"status\":\"error\""), "json: {json}");
    assert!(json.contains("\"phase\":\"parser\""), "json: {json}");
    assert!(
        json.contains("\"node_id\":\"filtro_trafico::evaluar_amenaza\""),
        "json: {json}"
    );
    assert!(
        json.contains("\"span\":{\"file\":\"src/defensa.bld\""),
        "json: {json}"
    );
    assert!(json.contains("\"message\":"), "json: {json}");
}

#[test]
fn parses_while_and_for_loops_with_invariants_and_decreases() {
    let src = r#"
        fn contar(n: i64) -> i64
            uses(none)
            requires n >= 0
        {
            let mut i = 0;
            let mut acc = 0;
            while i < n
                invariant i >= 0
                invariant i <= n
                decreases n - i
            {
                acc += i;
                i += 1;
            }
            for k in 0..n + 1
                invariant k >= 0
                decreases n + 1 - k
            {
                acc += k;
            }
            return acc;
        }
    "#;
    let res = parse("loops.bld", src);
    assert!(res.is_ok(), "diagnósticos: {:?}", res.diagnostics);
    let Item::Fn(f) = &res.program.items[0] else {
        panic!("se esperaba Fn");
    };
    assert!(matches!(
        &f.body.stmts[2].kind,
        StmtKind::While {
            invariants,
            decreases: Some(_),
            ..
        } if invariants.len() == 2
    ));
    assert!(matches!(
        &f.body.stmts[3].kind,
        StmtKind::For {
            binding,
            end: Expr {
                kind: ExprKind::Binary { op: BinaryOp::Add, .. },
                ..
            },
            invariants,
            decreases: Some(_),
            ..
        } if binding == "k" && invariants.len() == 1
    ));
}

#[test]
fn parses_slice_types_array_literals_indexing_and_quantified_ranges() {
    let src = r#"
        fn buscar(arr: read [i64], out: write [i64], target: i64) -> i64
            uses(none)
            ensures forall k in 0..len(arr) => arr[k] >= 0
        {
            let local: [i64] = [10, 20, 30];
            let empty = [];
            out[0] = local[1] + arr[0];
            out[0] += 1;
            return out[0];
        }
    "#;
    let res = parse("arrays.bld", src);
    assert!(res.is_ok(), "diagnósticos: {:?}", res.diagnostics);
    let Item::Fn(f) = &res.program.items[0] else {
        panic!("se esperaba Fn");
    };
    assert_eq!(f.params[0].ty.access, Some(AccessMode::Read));
    assert_eq!(f.params[0].ty.name, "[i64]");
    assert_eq!(
        f.params[0].ty.slice_elem().map(|e| e.name.as_str()),
        Some("i64")
    );
    assert_eq!(f.params[1].ty.access, Some(AccessMode::Write));
    assert_eq!(f.params[1].ty.name, "[i64]");

    assert!(matches!(
        &f.contracts[0].expr.kind,
        ExprKind::Quantifier {
            kind: QuantifierKind::ForAll,
            domain: d,
            ..
        } if matches!(d.kind, ExprKind::Range { .. })
    ));

    assert!(matches!(
        &f.body.stmts[0].kind,
        StmtKind::Let {
            ty: Some(t),
            value: Expr { kind: ExprKind::ArrayLit(elems), .. },
            ..
        } if t.name == "[i64]" && elems.len() == 3
    ));
    assert!(matches!(
        &f.body.stmts[1].kind,
        StmtKind::Let {
            value: Expr { kind: ExprKind::ArrayLit(elems), .. },
            ..
        } if elems.is_empty()
    ));
    assert!(matches!(
        &f.body.stmts[2].kind,
        StmtKind::Assign {
            target: Expr {
                kind: ExprKind::Index { .. },
                ..
            },
            op: AssignOp::Assign,
            ..
        }
    ));
}

#[test]
fn reports_duplicate_decreases_and_non_range_for() {
    let dup_dec = r#"
        fn bad(n: i64) uses(none) {
            while n > 0 decreases n decreases n - 1 {
                return;
            }
        }
    "#;
    let res_dup = parse("dup_dec.bld", dup_dec);
    assert!(!res_dup.is_ok());
    assert!(res_dup.diagnostics.iter().any(|d| d.code == "E2001"));

    let bad_for = r#"
        fn bad_for(arr: [i64]) uses(none) {
            for x in arr {
                return;
            }
        }
    "#;
    let res_for = parse("bad_for.bld", bad_for);
    assert!(!res_for.is_ok());
    assert!(res_for.diagnostics.iter().any(|d| d.code == "E2001"));
}

#[test]
fn parses_path_and_module_imports_and_string_literals() {
    let src = r#"
        import "std/math.bld";
        import std::array;
        import std::io as io_mod;

        fn greet(msg: str) -> str uses(none) {
            let local: str = "hola\0mundo\n";
            return msg;
        }
    "#;
    let res = parse("imports.bld", src);
    assert!(res.is_ok(), "diagnósticos: {:?}", res.diagnostics);
    assert_eq!(res.program.imports.len(), 3);
    assert_eq!(
        res.program.imports[0].target,
        ImportTarget::Path("std/math.bld".to_string())
    );
    assert_eq!(res.program.imports[0].to_file_path(), "std/math.bld");
    assert_eq!(
        res.program.imports[1].target,
        ImportTarget::Module(vec!["std".to_string(), "array".to_string()])
    );
    assert_eq!(res.program.imports[1].to_file_path(), "std/array.bld");
    assert_eq!(res.program.imports[2].alias.as_deref(), Some("io_mod"));

    let Item::Fn(f) = &res.program.items[0] else {
        panic!("se esperaba Fn");
    };
    assert_eq!(f.params[0].ty.name, "str");
    assert_eq!(f.return_type.as_ref().map(|t| t.name.as_str()), Some("str"));
    assert!(matches!(
        &f.body.stmts[0].kind,
        StmtKind::Let {
            ty: Some(t),
            value: Expr { kind: ExprKind::StringLit(s), .. },
            ..
        } if t.name == "str" && s == "hola\0mundo\n"
    ));
}

#[test]
fn parses_struct_decl_literal_chained_field_access_and_disambiguation() {
    let src = r#"
        struct Point { x: i64, y: i64 }
        struct Boxed { origin: Point, label: str }

        fn demo(flag: bool, limit: i64) -> i64
            uses(none)
            requires limit >= 0
            decreases limit
        {
            let mut p = Point { x: 10, y: 20 };
            let b = Boxed { origin: Point { x: 1, y: 2 }, label: "ok" };
            let px = b.origin.x;
            p.x = 30;
            if flag {
                return px;
            }
            let mut i = 0;
            while i < limit
                invariant i >= 0
                decreases limit
            {
                i += 1;
            }
            for k in 0..limit {
                p.y += k;
            }
            return p.x + p.y;
        }
    "#;
    let res = parse("structs.bld", src);
    assert!(res.is_ok(), "diagnósticos: {:?}", res.diagnostics);
    assert_eq!(res.program.items.len(), 3);
    assert!(matches!(
        &res.program.items[0],
        Item::Struct(s) if s.name == "Point" && s.fields.len() == 2
    ));
    let Item::Fn(f) = &res.program.items[2] else {
        panic!("se esperaba Fn");
    };
    assert!(matches!(
        &f.body.stmts[0].kind,
        StmtKind::Let {
            mutable: true,
            value: Expr { kind: ExprKind::StructLit { path, fields }, .. },
            ..
        } if path == &vec!["Point".to_string()] && fields.len() == 2
    ));
    assert!(matches!(
        &f.body.stmts[2].kind,
        StmtKind::Let {
            value: Expr {
                kind: ExprKind::FieldAccess {
                    object,
                    field
                },
                ..
            },
            ..
        } if field == "x" && matches!(&object.kind, ExprKind::FieldAccess { field: f2, .. } if f2 == "origin")
    ));
}

#[test]
fn parses_enum_decl_and_match_as_expr_and_stmt_with_all_patterns() {
    let src = r#"
        enum Event {
            Ping,
            Value(i64),
            Pair(i64, i64),
            Msg(str, [i64]),
        }

        fn eval(ev: Event, flag: bool, code: i64) -> i64 uses(none) {
            let v = match ev {
                Event::Ping => 0,
                Event::Value(x) => x,
                Event::Pair(a, _) => a + 1,
                Event::Msg(_, xs) => len(xs)
            };

            match ev {
                Event::Ping => {
                    let _tmp = 1;
                }
                _ => {
                    let _tmp2 = 2;
                },
            }

            let b = match flag {
                true => 1,
                false => 0,
            };

            let c = match code {
                -1 => 10,
                0 => 20,
                _ => 30,
            };

            return v + b + c;
        }
    "#;
    let res = parse("enums_match.bld", src);
    assert!(res.is_ok(), "diagnósticos: {:?}", res.diagnostics);
    let Item::Enum(e) = &res.program.items[0] else {
        panic!("se esperaba Enum");
    };
    assert_eq!(e.name, "Event");
    assert_eq!(e.variants.len(), 4);
    assert_eq!(e.variants[0].fields.len(), 0);
    assert_eq!(e.variants[1].fields.len(), 1);
    assert_eq!(e.variants[2].fields.len(), 2);
    assert_eq!(e.variants[3].fields.len(), 2);

    let Item::Fn(f) = &res.program.items[1] else {
        panic!("se esperaba Fn");
    };
    assert_eq!(f.body.stmts.len(), 5);
    assert!(matches!(
        &f.body.stmts[0].kind,
        StmtKind::Let {
            value: Expr { kind: ExprKind::Match { arms, .. }, .. },
            ..
        } if arms.len() == 4
    ));
    assert!(matches!(
        &f.body.stmts[1].kind,
        StmtKind::Expr(Expr { kind: ExprKind::Match { arms, .. }, .. })
            if arms.len() == 2
            && matches!(arms[0].body, MatchArmBody::Block(_))
            && matches!(arms[1].pattern.kind, PatternKind::Wildcard)
    ));
    assert!(matches!(
        &f.body.stmts[3].kind,
        StmtKind::Let {
            value: Expr { kind: ExprKind::Match { arms, .. }, .. },
            ..
        } if matches!(arms[0].pattern.kind, PatternKind::IntLit(-1))
            && matches!(arms[1].pattern.kind, PatternKind::IntLit(0))
            && matches!(arms[2].pattern.kind, PatternKind::Wildcard)
    ));
}

#[test]
fn reports_invalid_match_pattern_syntax() {
    let src = r#"
        fn bad(x: i64) -> i64 uses(none) {
            return match x {
                foo => 1,
                _ => 0,
            };
        }
    "#;
    let res = parse("bad_pat.bld", src);
    assert!(!res.is_ok());
    assert!(res.diagnostics.iter().any(|d| d.code == "E2001"));
}

#[test]
fn parses_arena_blocks_with_optional_capacity_and_builtins() {
    let src = r#"
        fn build(out_a: write Arena, cap: i64) -> str uses(alloc) {
            arena a {
                let arr = arena_alloc_array(a, 4, 0);
                let s = arena_clone_str(a, "hola");
                let c = arena_concat_str(out_a, s, "!");
                arena b(cap * 2) {
                    let _inner = arena_alloc_array(b, 2, 1);
                }
                return c;
            }
        }
    "#;
    let res = parse("arena.bld", src);
    assert!(res.is_ok(), "diagnósticos: {:?}", res.diagnostics);
    let Item::Fn(f) = &res.program.items[0] else {
        panic!("se esperaba Fn");
    };
    assert_eq!(f.params[0].ty.access, Some(AccessMode::Write));
    assert_eq!(f.params[0].ty.name, "Arena");
    let StmtKind::Arena {
        name,
        capacity,
        body,
    } = &f.body.stmts[0].kind
    else {
        panic!("se esperaba StmtKind::Arena");
    };
    assert_eq!(name, "a");
    assert!(capacity.is_none());
    assert_eq!(body.stmts.len(), 5);
    assert!(matches!(
        &body.stmts[3].kind,
        StmtKind::Arena {
            name: inner_name,
            capacity: Some(_),
            ..
        } if inner_name == "b"
    ));
}

#[test]
fn parses_option_result_type_args_nested_try_short_patterns_and_slash_imports() {
    let src = r#"
        import std/string;
        import std/arena;
        import std::array;
        import "std/math.bld";

        struct Wrap { field: i64 }

        fn process(opt: Option<Result<i64, str>>, w: Option<Wrap>) -> Result<i64, str> uses(none) {
            if w?.field > 0 {
                let x = match opt {
                    Some(r) => r?,
                    None => 0,
                };
                return Ok(x);
            }
            let r2 = opt?;
            return match r2 {
                Ok(v) => Result::Ok(v),
                Err(e) => Result::Err(e),
            };
        }
    "#;
    let res = parse("opt_res.bld", src);
    assert!(res.is_ok(), "diagnósticos: {:?}", res.diagnostics);

    assert_eq!(res.program.imports.len(), 4);
    assert_eq!(
        res.program.imports[0].target,
        ImportTarget::Module(vec!["std".to_string(), "string".to_string()])
    );
    assert_eq!(res.program.imports[0].to_file_path(), "std/string.bld");
    assert_eq!(
        res.program.imports[1].target,
        ImportTarget::Module(vec!["std".to_string(), "arena".to_string()])
    );
    assert_eq!(
        res.program.imports[2].target,
        ImportTarget::Module(vec!["std".to_string(), "array".to_string()])
    );
    assert_eq!(
        res.program.imports[3].target,
        ImportTarget::Path("std/math.bld".to_string())
    );

    let Item::Fn(f) = &res.program.items[1] else {
        panic!("se esperaba Fn");
    };
    assert_eq!(f.params[0].ty.name, "Option");
    assert_eq!(f.params[0].ty.type_args.len(), 1);
    assert_eq!(f.params[0].ty.type_args[0].name, "Result");
    assert_eq!(f.params[0].ty.type_args[0].type_args.len(), 2);
    assert_eq!(f.params[0].ty.type_args[0].type_args[0].name, "i64");
    assert_eq!(f.params[0].ty.type_args[0].type_args[1].name, "str");

    assert_eq!(f.return_type.as_ref().unwrap().name, "Result");
    assert_eq!(f.return_type.as_ref().unwrap().type_args.len(), 2);

    // `if w?.field > 0`
    let StmtKind::If {
        condition: Expr {
            kind: ExprKind::Binary { left, .. },
            ..
        },
        then_branch,
        ..
    } = &f.body.stmts[0].kind
    else {
        panic!("se esperaba If");
    };
    assert!(matches!(
        &left.kind,
        ExprKind::FieldAccess {
            object,
            field
        } if field == "field" && matches!(&object.kind, ExprKind::Try { .. })
    ));

    // Short patterns `Some(r)` / `None`
    let StmtKind::Let {
        value: Expr {
            kind: ExprKind::Match { arms, .. },
            ..
        },
        ..
    } = &then_branch.stmts[0].kind
    else {
        panic!("se esperaba Let match");
    };
    assert!(matches!(
        &arms[0].pattern.kind,
        PatternKind::Variant { path, bindings } if path == &vec!["Some".to_string()] && bindings.len() == 1
    ));
    assert!(matches!(
        &arms[1].pattern.kind,
        PatternKind::Variant { path, bindings } if path == &vec!["None".to_string()] && bindings.is_empty()
    ));

    let hm_arena_src = r#"
        hot_module arena {
            fn clone_it(a: Arena, s: str) -> str uses(alloc) {
                return arena_clone_str(a, s);
            }
        }
        fn use_it(a: Arena) -> str uses(alloc) {
            return arena::clone_it(a, "ok");
        }
    "#;
    let hm_res = parse("hm_arena.bld", hm_arena_src);
    assert!(hm_res.is_ok(), "diagnósticos: {:?}", hm_res.diagnostics);
}
