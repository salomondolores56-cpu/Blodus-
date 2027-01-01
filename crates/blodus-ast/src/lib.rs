//! Estructuras del AST, Spans y diagnósticos JSON de Blodus.

pub mod ast;
pub mod diagnostic;
pub mod span;

pub use ast::*;
pub use diagnostic::*;
pub use span::Span;

/// Identificador canónico de este crate dentro del workspace.
pub const CRATE_NAME: &str = "blodus-ast";

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use super::*;

    #[test]
    fn identifies_crate() {
        assert_eq!(CRATE_NAME, "blodus-ast");
    }

    #[test]
    fn merges_spans_across_range() {
        let a = Span::new("src/main.bld", 10, 14, 2, 3);
        let b = Span::new("src/main.bld", 20, 26, 2, 13);
        let merged = a.merge(&b);
        assert_eq!(merged.start, 10);
        assert_eq!(merged.end, 26);
        assert_eq!(merged.line, 2);
        assert_eq!(merged.col, 3);
        assert_eq!(b.merge(&a), merged);
    }

    #[test]
    fn formats_verifier_counterexample_json_pretty() {
        let mut ce = BTreeMap::new();
        ce.insert("p.entropia".to_string(), CounterexampleValue::Float(7.6));
        ce.insert(
            "result".to_string(),
            CounterexampleValue::Str("Accion::Permitir".to_string()),
        );
        ce.insert("tasa_rafaga".to_string(), CounterexampleValue::Int(10001));

        let diag = Diagnostic::error(
            DiagnosticPhase::Verifier,
            "E4001",
            Span::new("src/defensa.bld", 100, 120, 14, 9),
            "Postcondición 'ensures' no demostrada",
        )
        .with_node_id("filtro_trafico::evaluar_amenaza")
        .with_counterexample(ce);

        let expected = "\
{
  \"status\": \"error\",
  \"phase\": \"verifier\",
  \"code\": \"E4001\",
  \"node_id\": \"filtro_trafico::evaluar_amenaza\",
  \"span\": { \"file\": \"src/defensa.bld\", \"line\": 14, \"col\": 9 },
  \"message\": \"Postcondición 'ensures' no demostrada\",
  \"counterexample\": {
    \"p.entropia\": 7.6,
    \"result\": \"Accion::Permitir\",
    \"tasa_rafaga\": 10001
  }
}";
        assert_eq!(diag.to_json_pretty(), expected);
    }

    #[test]
    fn escapes_json_strings() {
        let diag = Diagnostic::error(
            DiagnosticPhase::Parser,
            "E2001",
            Span::new("a\\b.bld", 0, 1, 1, 1),
            "token \"x\"\nline2\t\x07",
        );
        let json = diag.to_json();
        assert!(json.contains("\"file\":\"a\\\\b.bld\""));
        assert!(json.contains("\"message\":\"token \\\"x\\\"\\nline2\\t\\u0007\""));
    }

    #[test]
    fn includes_kind_in_json_only_when_present() {
        let base = Diagnostic::error(
            DiagnosticPhase::Verifier,
            "E4001",
            Span::new("loop.bld", 0, 1, 1, 1),
            "Postcondición fallida",
        );
        assert!(!base.to_json().contains("\"kind\""));

        let with_kind = base.with_kind("postcondition");
        assert!(with_kind.to_json().contains("\"kind\":\"postcondition\""));
    }
}
