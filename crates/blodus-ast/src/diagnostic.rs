//! Diagnósticos estructurados y serialización JSON determinista (Sección 4.3).

use std::collections::BTreeMap;
use std::fmt::Write as _;

use crate::span::Span;

/// Severidad del diagnóstico.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DiagnosticStatus {
    Error,
    Warning,
}

impl DiagnosticStatus {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::Error => "error",
            Self::Warning => "warning",
        }
    }
}

/// Fase del compilador que emitió el diagnóstico.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DiagnosticPhase {
    Lexer,
    Parser,
    Hir,
    Verifier,
    Smg,
    Codegen,
}

impl DiagnosticPhase {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::Lexer => "lexer",
            Self::Parser => "parser",
            Self::Hir => "hir",
            Self::Verifier => "verifier",
            Self::Smg => "smg",
            Self::Codegen => "codegen",
        }
    }
}

/// Valor concreto reportado en un contraejemplo SMT.
#[derive(Debug, Clone, PartialEq)]
pub enum CounterexampleValue {
    Int(i64),
    Float(f64),
    Bool(bool),
    Str(String),
}

impl CounterexampleValue {
    fn write_json(&self, out: &mut String) {
        match self {
            Self::Int(v) => {
                let _ = write!(out, "{v}");
            }
            Self::Float(v) => {
                if v.is_finite() {
                    let _ = write!(out, "{v}");
                } else {
                    write_json_string(&v.to_string(), out);
                }
            }
            Self::Bool(v) => {
                out.push_str(if *v { "true" } else { "false" });
            }
            Self::Str(s) => write_json_string(s, out),
        }
    }
}

/// Diagnóstico estructurado compatible con `--format=json`.
#[derive(Debug, Clone, PartialEq)]
pub struct Diagnostic {
    pub status: DiagnosticStatus,
    pub phase: DiagnosticPhase,
    pub code: String,
    pub kind: Option<String>,
    pub node_id: Option<String>,
    pub span: Span,
    pub message: String,
    pub counterexample: Option<BTreeMap<String, CounterexampleValue>>,
}

impl Diagnostic {
    /// Crea un diagnóstico de error sin `node_id` ni contraejemplo.
    pub fn error(
        phase: DiagnosticPhase,
        code: impl Into<String>,
        span: Span,
        message: impl Into<String>,
    ) -> Self {
        Self {
            status: DiagnosticStatus::Error,
            phase,
            code: code.into(),
            kind: None,
            node_id: None,
            span,
            message: message.into(),
            counterexample: None,
        }
    }

    /// Crea un diagnóstico de advertencia.
    pub fn warning(
        phase: DiagnosticPhase,
        code: impl Into<String>,
        span: Span,
        message: impl Into<String>,
    ) -> Self {
        Self {
            status: DiagnosticStatus::Warning,
            phase,
            code: code.into(),
            kind: None,
            node_id: None,
            span,
            message: message.into(),
            counterexample: None,
        }
    }

    /// Asigna la clase/subtipo estructurado de diagnóstico (p. ej. `invariant_initiation`).
    pub fn with_kind(mut self, kind: impl Into<String>) -> Self {
        self.kind = Some(kind.into());
        self
    }

    /// Asigna el identificador del nodo semántico afectado.
    pub fn with_node_id(mut self, node_id: impl Into<String>) -> Self {
        self.node_id = Some(node_id.into());
        self
    }

    /// Adjunta un contraejemplo concreto producido por el verificador formal.
    pub fn with_counterexample(
        mut self,
        counterexample: BTreeMap<String, CounterexampleValue>,
    ) -> Self {
        self.counterexample = Some(counterexample);
        self
    }

    /// Serializa el diagnóstico como JSON compacto y determinista.
    pub fn to_json(&self) -> String {
        let mut out = String::new();
        self.write_json(&mut out, false);
        out
    }

    /// Serializa el diagnóstico como JSON legible siguiendo el formato de la Sección 4.3.
    pub fn to_json_pretty(&self) -> String {
        let mut out = String::new();
        self.write_json(&mut out, true);
        out
    }

    fn write_json(&self, out: &mut String, pretty: bool) {
        let nl = if pretty { "\n" } else { "" };
        let sep = if pretty { ": " } else { ":" };
        let ind = if pretty { "  " } else { "" };
        let ind2 = if pretty { "    " } else { "" };
        let comma_nl = if pretty { ",\n" } else { "," };

        out.push('{');
        out.push_str(nl);

        write_kv_str(out, ind, "status", sep, self.status.as_str());
        out.push_str(comma_nl);
        write_kv_str(out, ind, "phase", sep, self.phase.as_str());
        out.push_str(comma_nl);
        write_kv_str(out, ind, "code", sep, &self.code);
        out.push_str(comma_nl);

        if let Some(kind) = &self.kind {
            write_kv_str(out, ind, "kind", sep, kind);
            out.push_str(comma_nl);
        }

        if let Some(node_id) = &self.node_id {
            write_kv_str(out, ind, "node_id", sep, node_id);
            out.push_str(comma_nl);
        }

        out.push_str(ind);
        write_json_string("span", out);
        out.push_str(sep);
        out.push('{');
        if pretty {
            out.push(' ');
        }
        write_json_string("file", out);
        out.push_str(sep);
        write_json_string(&self.span.file, out);
        out.push_str(if pretty { ", " } else { "," });
        write_json_string("line", out);
        out.push_str(sep);
        let _ = write!(out, "{}", self.span.line);
        out.push_str(if pretty { ", " } else { "," });
        write_json_string("col", out);
        out.push_str(sep);
        let _ = write!(out, "{}", self.span.col);
        if pretty {
            out.push(' ');
        }
        out.push('}');
        out.push_str(comma_nl);

        write_kv_str(out, ind, "message", sep, &self.message);

        if let Some(ce) = &self.counterexample {
            out.push_str(comma_nl);
            out.push_str(ind);
            write_json_string("counterexample", out);
            out.push_str(sep);
            out.push('{');
            if !ce.is_empty() {
                out.push_str(nl);
                for (i, (k, v)) in ce.iter().enumerate() {
                    if i > 0 {
                        out.push_str(comma_nl);
                    }
                    out.push_str(ind2);
                    write_json_string(k, out);
                    out.push_str(sep);
                    v.write_json(out);
                }
                out.push_str(nl);
                out.push_str(ind);
            }
            out.push('}');
        }

        out.push_str(nl);
        out.push('}');
    }
}

fn write_kv_str(out: &mut String, indent: &str, key: &str, sep: &str, val: &str) {
    out.push_str(indent);
    write_json_string(key, out);
    out.push_str(sep);
    write_json_string(val, out);
}

/// Escapa una cadena de texto según RFC 8259.
pub fn write_json_string(input: &str, out: &mut String) {
    out.push('"');
    for ch in input.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}
