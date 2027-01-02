use std::fs;
use std::path::PathBuf;

use blodus_hir::{lower_and_check, HirModule, NodeId};
use blodus_parser::parse;

use crate::{
    estimate_tokens, interface_hash, SemanticGraph, SemanticMemoryGraph, SmgError, CRATE_NAME,
};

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

fn temp_redb_path(label: &str) -> PathBuf {
    std::env::temp_dir().join(format!("blodus_smg_{}_{}.redb", std::process::id(), label))
}

#[test]
fn identifies_crate() {
    assert_eq!(CRATE_NAME, "blodus-smg");
}

#[test]
fn hashes_are_deterministic_and_ignore_comments_and_whitespace() {
    let src_a = r#"
        fn sumar(a: i32, b: i32) -> i32
            uses(none)
            requires a >= 0
        {
            return a + b;
        }
    "#;
    let src_b = r#"
        fn sumar(a: i32, b: i32) -> i32
            uses(none)
            requires   a   >=   0
        {
            // comentario agregado
            return    a   +   b;
        }
    "#;

    let hir_a = build_hir("a.bld", src_a);
    let hir_b = build_hir("b.bld", src_b);

    let mut smg = SemanticGraph::in_memory();
    let added = smg.compute_diff(&hir_a);
    assert_eq!(added, vec![NodeId::from("sumar")]);

    let h1 = smg.current_hash(&NodeId::from("sumar")).unwrap();
    assert_eq!(h1.to_hex().len(), 64);

    let diff_b = smg.compute_diff(&hir_b);
    assert!(diff_b.is_empty(), "cambios inesperados: {diff_b:?}");
    let h2 = smg.current_hash(&NodeId::from("sumar")).unwrap();
    assert_eq!(h1, h2);
}

#[test]
fn isolation_property_body_change_does_not_invalidate_caller() {
    let v1 = r#"
        fn hoja(x: i32) -> i32
            uses(none)
            requires x >= 0
        {
            return x + 1;
        }
        fn raiz(x: i32) -> i32
            uses(none)
        {
            return hoja(x);
        }
    "#;
    let v2 = r#"
        fn hoja(x: i32) -> i32
            uses(none)
            requires x >= 0
        {
            let tmp = x * 2;
            return tmp + 1;
        }
        fn raiz(x: i32) -> i32
            uses(none)
        {
            return hoja(x);
        }
    "#;

    let mut smg = SemanticGraph::in_memory();
    let _ = smg.compute_diff(&build_hir("m.bld", v1));

    let report = smg.compute_diff_report(&build_hir("m.bld", v2));
    assert_eq!(report.body_changed, vec![NodeId::from("hoja")]);
    assert!(report.interface_changed.is_empty());
    assert!(report.invalidated_by_dependency.is_empty());
    assert_eq!(report.changed(), vec![NodeId::from("hoja")]);
}

#[test]
fn contract_change_propagates_one_level_only() {
    let v1 = r#"
        fn hoja(x: i32) -> i32
            uses(none)
            requires x >= 0
        {
            return x + 1;
        }
        fn raiz(x: i32) -> i32 uses(none) {
            return hoja(x);
        }
        fn tronco(x: i32) -> i32 uses(none) {
            return raiz(x);
        }
    "#;
    let v2 = r#"
        fn hoja(x: i32) -> i32
            uses(none)
            requires x >= 10
        {
            return x + 1;
        }
        fn raiz(x: i32) -> i32 uses(none) {
            return hoja(x);
        }
        fn tronco(x: i32) -> i32 uses(none) {
            return raiz(x);
        }
    "#;

    let mut smg = SemanticGraph::in_memory();
    let _ = smg.compute_diff(&build_hir("m.bld", v1));

    let report = smg.compute_diff_report(&build_hir("m.bld", v2));
    assert_eq!(report.interface_changed, vec![NodeId::from("hoja")]);
    assert_eq!(report.invalidated_by_dependency, vec![NodeId::from("raiz")]);
    let changed = report.changed();
    assert!(!changed.contains(&NodeId::from("tronco")));
}

#[test]
fn param_refinement_change_updates_interface_hash() {
    let v1 = "fn validar(x: i32 where x > 0) -> i32 uses(none) { return x; }";
    let v2 = "fn validar(x: i32 where x > 1) -> i32 uses(none) { return x; }";

    let hir1 = build_hir("p.bld", v1);
    let hir2 = build_hir("p.bld", v2);
    let id = NodeId::from("validar");
    assert_ne!(
        interface_hash(hir1.get(&id).unwrap()),
        interface_hash(hir2.get(&id).unwrap())
    );
}

#[test]
fn type_refinement_change_invalidates_referencing_fn() {
    let v1 = r#"
        type Porcentaje = u8 where self <= 100;
        fn ajustar(p: Porcentaje) -> u8 uses(none) {
            return p;
        }
    "#;
    let v2 = r#"
        type Porcentaje = u8 where self <= 99;
        fn ajustar(p: Porcentaje) -> u8 uses(none) {
            return p;
        }
    "#;

    let mut smg = SemanticGraph::in_memory();
    let _ = smg.compute_diff(&build_hir("t.bld", v1));

    let report = smg.compute_diff_report(&build_hir("t.bld", v2));
    assert_eq!(report.interface_changed, vec![NodeId::from("Porcentaje")]);
    assert_eq!(
        report.invalidated_by_dependency,
        vec![NodeId::from("ajustar")]
    );
}

#[test]
fn detects_added_and_removed_nodes_and_clears_verified_entry() {
    let v1 = r#"
        fn mantener() uses(none) {}
        fn borrar() uses(none) {}
    "#;
    let v2 = r#"
        fn mantener() uses(none) {}
        fn nueva() uses(none) {}
    "#;

    let mut smg = SemanticGraph::in_memory();
    let _ = smg.compute_diff(&build_hir("m.bld", v1));
    let borrar_id = NodeId::from("borrar");
    let borrar_hash = smg.current_hash(&borrar_id).unwrap();
    smg.mark_verified(borrar_id.clone(), borrar_hash);
    assert!(smg.is_verified_cached(&borrar_id, &borrar_hash));

    let report = smg.compute_diff_report(&build_hir("m.bld", v2));
    assert_eq!(report.added, vec![NodeId::from("nueva")]);
    assert_eq!(report.removed, vec![borrar_id.clone()]);
    assert!(!smg.is_verified_cached(&borrar_id, &borrar_hash));
}

#[test]
fn verified_cache_tracks_hash_updates() {
    let v1 = "fn calc(x: i32) -> i32 uses(none) { return x + 1; }";
    let v2 = "fn calc(x: i32) -> i32 uses(none) { return x + 2; }";

    let mut smg = SemanticGraph::in_memory();
    let id = NodeId::from("calc");
    let _ = smg.compute_diff(&build_hir("c.bld", v1));
    let h1 = smg.current_hash(&id).unwrap();
    assert!(!smg.is_verified_cached(&id, &h1));

    smg.mark_verified(id.clone(), h1);
    assert!(smg.is_verified_cached(&id, &h1));

    let changed = smg.compute_diff(&build_hir("c.bld", v2));
    assert_eq!(changed, vec![id.clone()]);
    let h2 = smg.current_hash(&id).unwrap();
    assert_ne!(h1, h2);
    assert!(!smg.is_verified_cached(&id, &h2));
}

#[test]
fn mutual_recursion_hashes_cleanly_without_cycles() {
    let src = r#"
        fn par(n: i32) -> bool uses(none) {
            if n == 0 {
                return true;
            }
            return impar(n - 1);
        }
        fn impar(n: i32) -> bool uses(none) {
            if n == 0 {
                return false;
            }
            return par(n - 1);
        }
    "#;

    let mut smg = SemanticGraph::in_memory();
    let hir = build_hir("rec.bld", src);
    let added = smg.compute_diff(&hir);
    assert_eq!(added.len(), 2);

    let par = NodeId::from("par");
    let impar = NodeId::from("impar");
    assert!(smg.semantic_deps().deps_of(&par).contains(&impar));
    assert!(smg.semantic_deps().users_of(&par).contains(&impar));
    assert!(smg.semantic_deps().deps_of(&impar).contains(&par));
    assert!(smg.semantic_deps().users_of(&impar).contains(&par));
}

#[test]
fn export_slice_includes_target_body_and_neighbor_contracts_only() {
    let src = r#"
        fn dep(x: i32) -> i32
            uses(none)
            requires x > 0
        {
            let secreto_dep = 9999;
            return x + secreto_dep;
        }
        fn objetivo(x: i32) -> i32
            uses(none)
            requires x > 0
        {
            let cuerpo_objetivo = dep(x);
            return cuerpo_objetivo;
        }
        fn caller(x: i32) -> i32
            uses(none)
            requires x > 0
        {
            let cuerpo_caller = 7777;
            return objetivo(x + cuerpo_caller);
        }
        fn no_relacionada() -> i32 uses(none) {
            let ajeno = 12345;
            return ajeno;
        }
    "#;

    let mut smg = SemanticGraph::in_memory();
    smg.register_source("s.bld", src);
    let _ = smg.compute_diff(&build_hir("s.bld", src));

    let slice = smg.export_slice(&NodeId::from("objetivo")).unwrap();
    assert!(slice.target_source.contains("cuerpo_objetivo"));
    let joined = slice.dependency_contracts.join("\n");
    assert!(joined.contains("fn dep("));
    assert!(joined.contains("requires x > 0"));
    assert!(!joined.contains("secreto_dep"));
    assert!(joined.contains("fn caller("));
    assert!(!joined.contains("cuerpo_caller"));
    assert!(!joined.contains("no_relacionada"));

    // Ejemplo B: debe incluir la declaración de `type Paquete`
    let ex_b = r#"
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
    let mut smg_b = SemanticGraph::in_memory();
    smg_b.register_source("defensa.bld", ex_b);
    let _ = smg_b.compute_diff(&build_hir("defensa.bld", ex_b));
    let slice_b = smg_b
        .export_slice(&NodeId::from("filtro_trafico::evaluar_amenaza"))
        .unwrap();
    assert!(slice_b
        .dependency_contracts
        .iter()
        .any(|c| c.contains("type Paquete")));
}

#[test]
fn slice_reduces_context_by_at_least_70_percent_on_large_repo() {
    let mut src = String::new();
    src.push_str(
        "fn dep_a(x: i32) -> i32 uses(none) requires x >= 0 {\n\
         \tlet a1 = x + 1;\n\
         \tlet a2 = a1 * 2;\n\
         \tlet a3 = a2 + 3;\n\
         \tlet a4 = a3 - 1;\n\
         \tlet a5 = a4 + a1;\n\
         \treturn a5;\n\
         }\n",
    );
    src.push_str(
        "fn dep_b(x: i32) -> i32 uses(none) requires x >= 0 {\n\
         \tlet b1 = x + 4;\n\
         \tlet b2 = b1 * 3;\n\
         \tlet b3 = b2 + 5;\n\
         \tlet b4 = b3 - 2;\n\
         \tlet b5 = b4 + b1;\n\
         \treturn b5;\n\
         }\n",
    );
    src.push_str(
        "fn target(x: i32) -> i32 uses(none) requires x >= 0 {\n\
         \tlet t1 = dep_a(x);\n\
         \tlet t2 = dep_b(x);\n\
         \tlet t3 = t1 + t2;\n\
         \tlet t4 = t3 * 2;\n\
         \tlet t5 = t4 + 1;\n\
         \treturn t5;\n\
         }\n",
    );
    src.push_str(
        "fn caller_fn(x: i32) -> i32 uses(none) requires x >= 0 {\n\
         \tlet c1 = target(x);\n\
         \tlet c2 = c1 + 1;\n\
         \tlet c3 = c2 * 2;\n\
         \tlet c4 = c3 + 3;\n\
         \tlet c5 = c4 - 1;\n\
         \treturn c5;\n\
         }\n",
    );
    for i in 0..10 {
        src.push_str(&format!(
            "fn helper_{i}(x: i32) -> i32 uses(none) requires x >= 0 {{\n\
             \tlet v1 = x + {i};\n\
             \tlet v2 = v1 * 2;\n\
             \tlet v3 = v2 + 7;\n\
             \tlet v4 = v3 - 3;\n\
             \tlet v5 = v4 + v1;\n\
             \tlet v6 = v5 * 3;\n\
             \treturn v6;\n\
             }}\n"
        ));
    }

    let mut smg = SemanticGraph::in_memory();
    smg.register_source("repo.bld", &src);
    let _ = smg.compute_diff(&build_hir("repo.bld", &src));

    let slice = smg.export_slice(&NodeId::from("target")).unwrap();
    let full_tokens = estimate_tokens(&src);
    assert!(
        slice.estimated_tokens * 10 <= full_tokens * 3,
        "slice={} tokens vs full={} tokens (esperado <= 30%)",
        slice.estimated_tokens,
        full_tokens
    );
}

#[test]
fn unknown_node_returns_e5001_json_diagnostic() {
    let smg = SemanticGraph::in_memory();
    let err = smg.export_slice(&NodeId::from("no_existe")).unwrap_err();
    assert!(matches!(err, SmgError::NodeNotFound(_)));
    let json = err.to_diagnostic("repo.bld").to_json();
    assert!(json.contains("\"phase\":\"smg\""), "json: {json}");
    assert!(json.contains("\"code\":\"E5001\""), "json: {json}");
    assert!(json.contains("\"node_id\":\"no_existe\""), "json: {json}");
}

#[test]
fn redb_persistence_round_trip_preserves_hashes_and_verified_cache() {
    let path = temp_redb_path("roundtrip");
    let _ = fs::remove_file(&path);

    let src = r#"
        fn pura(x: i32) -> i32 uses(none) requires x >= 0 {
            return x + 42;
        }
    "#;
    let hir = build_hir("persist.bld", src);
    let id = NodeId::from("pura");

    let hash = {
        let mut smg = SemanticGraph::open(&path).unwrap();
        let diff = smg.compute_diff(&hir);
        assert_eq!(diff, vec![id.clone()]);
        let h = smg.current_hash(&id).unwrap();
        smg.mark_verified(id.clone(), h);
        smg.save().unwrap();
        h
    };

    {
        let mut reopened = SemanticGraph::open(&path).unwrap();
        assert!(reopened.is_verified_cached(&id, &hash));
        let diff = reopened.compute_diff(&hir);
        assert!(diff.is_empty(), "diff inesperado tras reabrir: {diff:?}");
    }

    let _ = fs::remove_file(&path);
}

#[test]
fn loop_invariant_decreases_and_quantifier_changes_invalidate_redb_cache() {
    let path = temp_redb_path("loop_inv_cache");
    let _ = fs::remove_file(&path);

    let v1 = r#"
        fn sum_to(n: i64) -> i64
            uses(none)
            requires n >= 0
            ensures forall k in 0..n => k >= 0
        {
            let mut i = 0;
            let mut acc = 0;
            while i < n
                invariant i >= 0
                decreases n - i
            {
                acc += i;
                i += 1;
            }
            return acc;
        }
    "#;
    let v2_inv = r#"
        fn sum_to(n: i64) -> i64
            uses(none)
            requires n >= 0
            ensures forall k in 0..n => k >= 0
        {
            let mut i = 0;
            let mut acc = 0;
            while i < n
                invariant i >= 1
                decreases n - i
            {
                acc += i;
                i += 1;
            }
            return acc;
        }
    "#;
    let v3_dec = r#"
        fn sum_to(n: i64) -> i64
            uses(none)
            requires n >= 0
            ensures forall k in 0..n => k >= 0
        {
            let mut i = 0;
            let mut acc = 0;
            while i < n
                invariant i >= 1
                decreases n - i + 1
            {
                acc += i;
                i += 1;
            }
            return acc;
        }
    "#;

    let id = NodeId::from("sum_to");
    let hir1 = build_hir("loop.bld", v1);
    let hir2 = build_hir("loop.bld", v2_inv);
    let hir3 = build_hir("loop.bld", v3_dec);

    let h1 = {
        let mut smg = SemanticGraph::open(&path).unwrap();
        let _ = smg.compute_diff(&hir1);
        let h = smg.current_hash(&id).unwrap();
        smg.mark_verified(id.clone(), h);
        smg.save().unwrap();
        h
    };

    // Modificar `invariant` debe cambiar local_hash / full hash e invalidar la caché redb.
    let h2 = {
        let mut reopened = SemanticGraph::open(&path).unwrap();
        assert!(reopened.is_verified_cached(&id, &h1));
        let report = reopened.compute_diff_report(&hir2);
        assert_eq!(report.body_changed, vec![id.clone()]);
        let h = reopened.current_hash(&id).unwrap();
        assert_ne!(h1, h);
        assert!(!reopened.is_verified_cached(&id, &h));
        reopened.mark_verified(id.clone(), h);
        reopened.save().unwrap();
        h
    };

    // Modificar `decreases` también invalida la caché redb.
    {
        let mut reopened = SemanticGraph::open(&path).unwrap();
        let report = reopened.compute_diff_report(&hir3);
        assert_eq!(report.body_changed, vec![id.clone()]);
        let h3 = reopened.current_hash(&id).unwrap();
        assert_ne!(h2, h3);
        assert!(!reopened.is_verified_cached(&id, &h3));
    }

    let _ = fs::remove_file(&path);
}

#[test]
fn slice_element_type_refs_invalidate_dependents() {
    let v1 = r#"
        type Item = i64 where self >= 0;
        fn process(xs: read [Item]) -> i64 uses(none) {
            return len(xs);
        }
    "#;
    let v2 = r#"
        type Item = i64 where self >= 1;
        fn process(xs: read [Item]) -> i64 uses(none) {
            return len(xs);
        }
    "#;

    let mut smg = SemanticGraph::in_memory();
    let _ = smg.compute_diff(&build_hir("slice_ref.bld", v1));
    assert!(smg
        .semantic_deps()
        .deps_of(&NodeId::from("process"))
        .contains(&NodeId::from("Item")));

    let report = smg.compute_diff_report(&build_hir("slice_ref.bld", v2));
    assert_eq!(report.interface_changed, vec![NodeId::from("Item")]);
    assert_eq!(
        report.invalidated_by_dependency,
        vec![NodeId::from("process")]
    );
}

#[test]
fn struct_and_enum_layout_changes_invalidate_hash_and_dependents() {
    let v1 = r#"
        struct Point { x: i64, y: i64 }
        enum Event { Ping, Value(i64) }

        fn handle(ev: Event) -> i64 uses(none) {
            let p = Point { x: 1, y: 2 };
            return match ev {
                Event::Ping => p.x,
                Event::Value(v) => v + p.y,
            };
        }
    "#;
    let v2_struct_changed = r#"
        struct Point { x: i64, y: i64, z: i64 }
        enum Event { Ping, Value(i64) }

        fn handle(ev: Event) -> i64 uses(none) {
            let p = Point { x: 1, y: 2, z: 3 };
            return match ev {
                Event::Ping => p.x,
                Event::Value(v) => v + p.y,
            };
        }
    "#;
    let v3_enum_changed = r#"
        struct Point { x: i64, y: i64, z: i64 }
        enum Event { Ping, Value(i32) }

        fn handle(ev: Event) -> i64 uses(none) {
            let p = Point { x: 1, y: 2, z: 3 };
            return match ev {
                Event::Ping => p.x,
                Event::Value(v) => v + p.y,
            };
        }
    "#;

    let mut smg = SemanticGraph::in_memory();
    let hir1 = build_hir("se.bld", v1);
    let _ = smg.compute_diff(&hir1);
    let h_point_1 = smg.current_hash(&NodeId::from("Point")).unwrap();
    let h_event_1 = smg.current_hash(&NodeId::from("Event")).unwrap();
    let h_handle_1 = smg.current_hash(&NodeId::from("handle")).unwrap();

    let rep2 = smg.compute_diff_report(&build_hir("se.bld", v2_struct_changed));
    assert!(rep2.interface_changed.contains(&NodeId::from("Point")));
    assert_ne!(smg.current_hash(&NodeId::from("Point")).unwrap(), h_point_1);
    assert_ne!(
        smg.current_hash(&NodeId::from("handle")).unwrap(),
        h_handle_1
    );

    let rep3 = smg.compute_diff_report(&build_hir("se.bld", v3_enum_changed));
    assert!(rep3.interface_changed.contains(&NodeId::from("Event")));
    assert_ne!(smg.current_hash(&NodeId::from("Event")).unwrap(), h_event_1);
    assert!(rep3
        .invalidated_by_dependency
        .contains(&NodeId::from("handle")));
}

#[test]
fn export_slice_includes_struct_and_enum_used_in_signature_and_body() {
    let src = r#"
        struct Point { x: i64, y: i64 }
        enum Event { Ping, Value(i64) }
        struct Unrelated { flag: bool }

        fn helper(ev: Event) -> i64 uses(none) {
            let p = Point { x: 10, y: 20 };
            return match ev {
                Event::Ping => p.x,
                Event::Value(v) => v + p.y,
            };
        }

        fn other() -> i64 uses(none) {
            let u = Unrelated { flag: true };
            if u.flag {
                return 1;
            }
            return 0;
        }
    "#;

    let mut smg = SemanticGraph::in_memory();
    smg.register_source("slice_se.bld", src);
    let _ = smg.compute_diff(&build_hir("slice_se.bld", src));

    let slice = smg.export_slice(&NodeId::from("helper")).unwrap();
    let deps_text = slice.dependency_contracts.join("\n");
    assert!(
        deps_text.contains("struct Point { x: i64, y: i64 }"),
        "falta Point en slice:\n{deps_text}"
    );
    assert!(
        deps_text.contains("enum Event { Ping, Value(i64) }"),
        "falta Event en slice:\n{deps_text}"
    );
    assert!(
        !deps_text.contains("Unrelated"),
        "Unrelated se filtró en slice:\n{deps_text}"
    );
}

#[test]
fn arena_block_traverses_type_refs_and_invalidates_hash_on_change() {
    let v1 = r#"
        struct Item { v: i64 }

        fn build(cap: i64) -> i64 uses(alloc) {
            arena a(cap) {
                let p = Item { v: 7 };
                let arr = arena_alloc_array(a, 2, p.v);
                return arr[0];
            }
        }
    "#;
    let v2_cap = r#"
        struct Item { v: i64 }

        fn build(cap: i64) -> i64 uses(alloc) {
            arena a(cap + 16) {
                let p = Item { v: 7 };
                let arr = arena_alloc_array(a, 2, p.v);
                return arr[0];
            }
        }
    "#;

    let mut smg = SemanticGraph::in_memory();
    let _ = smg.compute_diff(&build_hir("arena_smg.bld", v1));
    let build_id = NodeId::from("build");
    assert!(
        smg.semantic_deps()
            .deps_of(&build_id)
            .contains(&NodeId::from("Item")),
        "deps de build deben incluir Item usado dentro de arena: {:?}",
        smg.semantic_deps().deps_of(&build_id)
    );
    let h1 = smg.current_hash(&build_id).unwrap();

    let rep2 = smg.compute_diff_report(&build_hir("arena_smg.bld", v2_cap));
    assert!(rep2.body_changed.contains(&build_id));
    assert_ne!(smg.current_hash(&build_id).unwrap(), h1);
}

#[test]
fn contract_type_refs_included_in_deps_and_slice() {
    let src = r#"
        enum Status { Ok, Err }
        struct Cfg { limit: i64 }

        fn check_status(x: i64) -> i64
            uses(none)
            requires Status::Ok == Status::Ok
            ensures result == (Cfg { limit: x }).limit
        {
            return x;
        }
    "#;

    let mut smg = SemanticGraph::in_memory();
    smg.register_source("contract_refs.bld", src);
    let _ = smg.compute_diff(&build_hir("contract_refs.bld", src));

    let fn_id = NodeId::from("check_status");
    let deps = smg.semantic_deps().deps_of(&fn_id);
    assert!(
        deps.contains(&NodeId::from("Status")),
        "deps deben incluir Status referenciado en requires: {deps:?}"
    );
    assert!(
        deps.contains(&NodeId::from("Cfg")),
        "deps deben incluir Cfg referenciado en ensures: {deps:?}"
    );

    let slice = smg.export_slice(&fn_id).unwrap();
    let deps_text = slice.dependency_contracts.join("\n");
    assert!(deps_text.contains("enum Status"), "{deps_text}");
    assert!(deps_text.contains("struct Cfg"), "{deps_text}");
}

#[test]
fn option_result_type_args_and_try_operator_update_deps_hashes_and_slice() {
    let v1 = r#"
        struct Payload { val: i64 }
        enum ParseErr { Empty, Bad }

        fn parse_item(flag: bool) -> Result<Option<Payload>, ParseErr> uses(none) {
            if flag {
                return Ok(Some(Payload { val: 42 }));
            }
            return Err(ParseErr::Empty);
        }

        fn run(flag: bool) -> Result<i64, ParseErr> uses(none) {
            let opt = parse_item(flag)?;
            return match opt {
                Some(p) => Ok(p.val),
                None => Ok(0),
            };
        }
    "#;
    let v2_type_arg_changed = r#"
        struct Payload { val: i32 }
        enum ParseErr { Empty, Bad }

        fn parse_item(flag: bool) -> Result<Option<Payload>, ParseErr> uses(none) {
            if flag {
                return Ok(Some(Payload { val: 42 }));
            }
            return Err(ParseErr::Empty);
        }

        fn run(flag: bool) -> Result<i32, ParseErr> uses(none) {
            let opt = parse_item(flag)?;
            return match opt {
                Some(p) => Ok(p.val),
                None => Ok(0),
            };
        }
    "#;

    let mut smg = SemanticGraph::in_memory();
    smg.register_source("opt_smg.bld", v1);
    let hir1 = build_hir("opt_smg.bld", v1);
    let _ = smg.compute_diff(&hir1);

    let parse_id = NodeId::from("parse_item");
    let run_id = NodeId::from("run");
    let parse_deps = smg.semantic_deps().deps_of(&parse_id);
    assert!(
        parse_deps.contains(&NodeId::from("Payload")),
        "deps de parse_item deben incluir Payload dentro de Result<Option<Payload>, ParseErr>: {parse_deps:?}"
    );
    assert!(
        parse_deps.contains(&NodeId::from("ParseErr")),
        "deps de parse_item deben incluir ParseErr: {parse_deps:?}"
    );

    let slice = smg.export_slice(&parse_id).unwrap();
    let deps_text = slice.dependency_contracts.join("\n");
    assert!(deps_text.contains("struct Payload"), "{deps_text}");
    assert!(deps_text.contains("enum ParseErr"), "{deps_text}");

    let h_run_1 = smg.current_hash(&run_id).unwrap();
    let rep2 = smg.compute_diff_report(&build_hir("opt_smg.bld", v2_type_arg_changed));
    assert!(rep2.interface_changed.contains(&NodeId::from("Payload")));
    assert!(rep2.interface_changed.contains(&run_id));
    assert_ne!(smg.current_hash(&run_id).unwrap(), h_run_1);
}

#[test]
fn option_type_arg_change_and_try_change_invalidate_hashes() {
    let v1 = "fn f(x: Option<i64>) -> Option<i64> uses(none) { return Some(x?); }";
    let v2_type = "fn f(x: Option<i32>) -> Option<i32> uses(none) { return Some(x?); }";
    let v3_no_try = "fn f(x: Option<i64>) -> Option<i64> uses(none) { return x; }";

    let mut smg = SemanticGraph::in_memory();
    let id = NodeId::from("f");
    let _ = smg.compute_diff(&build_hir("h.bld", v1));
    let h1 = smg.current_hash(&id).unwrap();

    let rep2 = smg.compute_diff_report(&build_hir("h.bld", v2_type));
    assert_eq!(rep2.interface_changed, vec![id.clone()]);
    let h2 = smg.current_hash(&id).unwrap();
    assert_ne!(h1, h2);

    let mut smg2 = SemanticGraph::in_memory();
    let _ = smg2.compute_diff(&build_hir("h.bld", v1));
    let rep3 = smg2.compute_diff_report(&build_hir("h.bld", v3_no_try));
    assert_eq!(rep3.body_changed, vec![id.clone()]);
    assert_ne!(smg2.current_hash(&id).unwrap(), h1);
}
