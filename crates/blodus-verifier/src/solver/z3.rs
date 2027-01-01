//! Driver SMT-LIB2 para invocar un ejecutable externo `z3` sin depender de `z3-sys`.

use std::collections::BTreeMap;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

use crate::rational::Rational;
use crate::solver::{SatResult, SmtBackend, SmtQuery};
use crate::term::{Model, Sort, Value};

const DEFAULT_TIMEOUT_SECS: u64 = 10;

/// Backend portable que ejecuta `z3 -in -smt2` sobre tuberías estándar.
#[derive(Clone, Debug)]
pub struct Z3ProcessSolver {
    program: PathBuf,
    timeout_secs: u64,
}

impl Z3ProcessSolver {
    pub fn new(program: impl Into<PathBuf>, timeout_secs: u64) -> Self {
        Self {
            program: program.into(),
            timeout_secs,
        }
    }

    /// Detecta `z3` usando la variable de entorno `BLODUS_Z3` o buscando `z3` en `PATH`.
    pub fn detect() -> Option<Self> {
        let program = std::env::var_os("BLODUS_Z3")
            .map(PathBuf::from)
            .unwrap_or_else(|| PathBuf::from("z3"));
        let status = Command::new(&program)
            .arg("-version")
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()
            .ok()?;
        status.success().then_some(Self {
            program,
            timeout_secs: DEFAULT_TIMEOUT_SECS,
        })
    }
}

impl SmtBackend for Z3ProcessSolver {
    fn name(&self) -> &'static str {
        "z3-smtlib2"
    }

    fn check(&self, query: &SmtQuery) -> SatResult {
        let script = query.to_smtlib2();
        let timeout_arg = format!("-T:{}", self.timeout_secs);

        let mut child = match Command::new(&self.program)
            .args(["-in", "-smt2", &timeout_arg])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
        {
            Ok(c) => c,
            Err(e) => return SatResult::Unknown(format!("No se pudo iniciar Z3: {e}")),
        };

        if let Some(mut stdin) = child.stdin.take() {
            let _ = stdin.write_all(script.as_bytes());
        }

        let output = match child.wait_with_output() {
            Ok(o) => o,
            Err(e) => return SatResult::Unknown(format!("Error esperando a Z3: {e}")),
        };

        let stdout = String::from_utf8_lossy(&output.stdout);
        parse_z3_response(&stdout, &query.sorts)
    }
}

/// Parsea la salida de Z3 para `(check-sat)` + `(get-value (...))`.
pub fn parse_z3_response(response: &str, sorts: &BTreeMap<String, Sort>) -> SatResult {
    let trimmed = response.trim();
    let mut lines = trimmed.lines().map(str::trim).filter(|l| !l.is_empty());
    let Some(first) = lines.next() else {
        return SatResult::Unknown("Respuesta vacía de Z3".to_string());
    };

    match first {
        "unsat" => SatResult::Unsat,
        "sat" => {
            let rest: String = lines.collect::<Vec<_>>().join("\n");
            if rest.is_empty() {
                return SatResult::Sat(Model::new());
            }
            match parse_get_value(&rest, sorts) {
                Ok(model) => SatResult::Sat(model),
                Err(msg) => SatResult::Unknown(msg),
            }
        }
        other => SatResult::Unknown(format!("Respuesta de Z3: {other}")),
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum SExpr {
    Atom(String),
    List(Vec<SExpr>),
}

fn tokenize_sexpr(input: &str) -> Vec<String> {
    let mut tokens = Vec::new();
    let bytes = input.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let ch = bytes[i] as char;
        if ch.is_whitespace() {
            i += 1;
        } else if ch == '(' || ch == ')' {
            tokens.push(ch.to_string());
            i += 1;
        } else if ch == '|' {
            let start = i;
            i += 1;
            while i < bytes.len() && bytes[i] != b'|' {
                i += 1;
            }
            if i < bytes.len() {
                i += 1;
            }
            tokens.push(input[start..i].to_string());
        } else {
            let start = i;
            while i < bytes.len() {
                let c = bytes[i] as char;
                if c.is_whitespace() || c == '(' || c == ')' {
                    break;
                }
                i += 1;
            }
            tokens.push(input[start..i].to_string());
        }
    }
    tokens
}

fn parse_sexpr(tokens: &[String], pos: &mut usize) -> Result<SExpr, String> {
    let Some(tok) = tokens.get(*pos) else {
        return Err("Fin inesperado en respuesta S-expression de Z3".to_string());
    };
    *pos += 1;
    if tok == "(" {
        let mut items = Vec::new();
        while let Some(next) = tokens.get(*pos) {
            if next == ")" {
                *pos += 1;
                return Ok(SExpr::List(items));
            }
            items.push(parse_sexpr(tokens, pos)?);
        }
        Err("Paréntesis sin cerrar en respuesta de Z3".to_string())
    } else if tok == ")" {
        Err("Paréntesis de cierre inesperado en respuesta de Z3".to_string())
    } else {
        Ok(SExpr::Atom(tok.clone()))
    }
}

fn parse_get_value(input: &str, sorts: &BTreeMap<String, Sort>) -> Result<Model, String> {
    let tokens = tokenize_sexpr(input);
    let mut pos = 0;
    let root = parse_sexpr(&tokens, &mut pos)?;
    let SExpr::List(pairs) = root else {
        return Err("Se esperaba una lista en get-value de Z3".to_string());
    };

    let mut model = Model::new();
    for pair in pairs {
        let SExpr::List(items) = pair else {
            continue;
        };
        if items.len() != 2 {
            continue;
        }
        let SExpr::Atom(raw_name) = &items[0] else {
            continue;
        };
        let name = strip_bars(raw_name).to_string();
        let sort = sorts.get(&name).unwrap_or(&Sort::Int);
        if let Sort::Array(elem_sort) = sort {
            extract_array_entries(&name, &items[1], elem_sort, &mut model);
            continue;
        }
        let value = parse_value(&items[1], sort)?;
        model.insert(name, value);
    }
    Ok(model)
}

fn extract_array_entries(name: &str, expr: &SExpr, elem_sort: &Sort, model: &mut Model) {
    if let SExpr::List(items) = expr {
        if items.len() == 4 {
            if let SExpr::Atom(op) = &items[0] {
                if op == "store" {
                    extract_array_entries(name, &items[1], elem_sort, model);
                    if let (Ok(Value::Int(idx)), Ok(val)) = (
                        parse_value(&items[2], &Sort::Int),
                        parse_value(&items[3], elem_sort),
                    ) {
                        model.insert(format!("{name}@{idx}"), val);
                    }
                }
            }
        }
    }
}

fn strip_bars(sym: &str) -> &str {
    sym.strip_prefix('|')
        .and_then(|s| s.strip_suffix('|'))
        .unwrap_or(sym)
}

fn parse_value(expr: &SExpr, sort: &Sort) -> Result<Value, String> {
    match expr {
        SExpr::Atom(atom) => {
            if atom == "true" {
                return Ok(Value::Bool(true));
            }
            if atom == "false" {
                return Ok(Value::Bool(false));
            }
            if matches!(sort, Sort::Real) {
                let r = Rational::from_decimal_str(atom)
                    .ok_or_else(|| format!("Racional inválido de Z3: '{atom}'"))?;
                Ok(Value::Real(r))
            } else if let Ok(v) = atom.parse::<i128>() {
                Ok(Value::Int(v))
            } else {
                let r = Rational::from_decimal_str(atom)
                    .ok_or_else(|| format!("Valor numérico inválido de Z3: '{atom}'"))?;
                if r.is_integer() {
                    Ok(Value::Int(r.num()))
                } else {
                    Ok(Value::Real(r))
                }
            }
        }
        SExpr::List(items) => {
            if items.len() == 2 {
                if let SExpr::Atom(op) = &items[0] {
                    if op == "-" {
                        return match parse_value(&items[1], sort)? {
                            Value::Int(v) => v
                                .checked_neg()
                                .map(Value::Int)
                                .ok_or_else(|| "Overflow negando entero de Z3".to_string()),
                            Value::Real(r) => r
                                .checked_neg()
                                .map(Value::Real)
                                .ok_or_else(|| "Overflow negando racional de Z3".to_string()),
                            Value::Bool(_) => Err("Negación aplicada a Bool en Z3".to_string()),
                        };
                    }
                }
            }
            if items.len() == 3 {
                if let SExpr::Atom(op) = &items[0] {
                    if op == "/" {
                        let a = value_as_rational(parse_value(&items[1], &Sort::Real)?)?;
                        let b = value_as_rational(parse_value(&items[2], &Sort::Real)?)?;
                        let r = a
                            .checked_div(&b)
                            .ok_or_else(|| "División inválida en valor de Z3".to_string())?;
                        return Ok(Value::Real(r));
                    }
                }
            }
            Err(format!("Expresión de valor Z3 no soportada: {expr:?}"))
        }
    }
}

fn value_as_rational(v: Value) -> Result<Rational, String> {
    match v {
        Value::Int(i) => Ok(Rational::from_int(i)),
        Value::Real(r) => Ok(r),
        Value::Bool(_) => Err("Se esperaba número en fracción de Z3".to_string()),
    }
}
