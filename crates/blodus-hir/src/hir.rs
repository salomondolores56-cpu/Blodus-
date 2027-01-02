//! Estructuras de la Representación Intermedia de Alto Nivel (HIR) de Blodus.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::{self, Write as _};

use blodus_ast::{
    AccessMode, BaseType, BinaryOp, ContractKind, Effects, EnumVariant, Field, Param, Pattern,
    PatternBindingKind, PatternKind, QuantifierKind, QueryItem, Span, TypeExpr, UnaryOp,
};

/// Identificador canónico y cualificado de un nodo en el HIR/SMG (p.ej. `modulo::fn`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NodeId(pub String);

impl NodeId {
    pub fn new(id: impl Into<String>) -> Self {
        Self(id.into())
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for NodeId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl From<&str> for NodeId {
    fn from(value: &str) -> Self {
        Self(value.to_string())
    }
}

impl From<String> for NodeId {
    fn from(value: String) -> Self {
        Self(value)
    }
}

/// Conjunto ordenado y determinista de capacidades declaradas en `uses(...)`.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct EffectSet {
    effects: BTreeSet<String>,
}

impl EffectSet {
    /// Crea un conjunto puro (`uses(none)`).
    pub fn none() -> Self {
        Self {
            effects: BTreeSet::new(),
        }
    }

    /// Construye un `EffectSet` a partir del nodo `Effects` del AST.
    pub fn from_ast(effects: &Effects) -> Self {
        match effects {
            Effects::None => Self::none(),
            Effects::List(items) => Self {
                effects: items.iter().cloned().collect(),
            },
        }
    }

    /// Devuelve `true` si el conjunto no contiene ningún efecto.
    pub fn is_pure(&self) -> bool {
        self.effects.is_empty()
    }

    /// Devuelve `true` si el efecto indicado está permitido.
    pub fn contains(&self, effect: &str) -> bool {
        self.effects.contains(effect)
    }

    /// Itera sobre los efectos en orden lexicográfico.
    pub fn iter(&self) -> impl Iterator<Item = &str> {
        self.effects.iter().map(String::as_str)
    }

    /// Devuelve los efectos requeridos por `self` que faltan en `allowed`, ordenados.
    pub fn missing_from(&self, allowed: &EffectSet) -> Vec<String> {
        self.effects.difference(&allowed.effects).cloned().collect()
    }

    /// Representación canónica sin espacios innecesarios.
    pub fn canonical_string(&self) -> String {
        if self.effects.is_empty() {
            "uses(none)".to_string()
        } else {
            let joined = self
                .effects
                .iter()
                .map(String::as_str)
                .collect::<Vec<_>>()
                .join(",");
            format!("uses({joined})")
        }
    }
}

/// Módulo HIR completo con nodos indexados y grafo de llamadas/dependencias.
#[derive(Debug, Clone, PartialEq, Default)]
pub struct HirModule {
    pub nodes: BTreeMap<NodeId, HirNode>,
    pub order: Vec<NodeId>,
    /// Dependencias salientes `Dep(v)`.
    pub dependencies: BTreeMap<NodeId, BTreeSet<NodeId>>,
    /// Llamadores entrantes `Callers(v)`.
    pub callers: BTreeMap<NodeId, BTreeSet<NodeId>>,
}

impl HirModule {
    pub fn get(&self, id: &NodeId) -> Option<&HirNode> {
        self.nodes.get(id)
    }

    pub fn dependencies_of(&self, id: &NodeId) -> BTreeSet<NodeId> {
        self.dependencies.get(id).cloned().unwrap_or_default()
    }

    pub fn callers_of(&self, id: &NodeId) -> BTreeSet<NodeId> {
        self.callers.get(id).cloned().unwrap_or_default()
    }
}

/// Nodo individual dentro del HIR.
#[derive(Debug, Clone, PartialEq)]
pub struct HirNode {
    pub id: NodeId,
    pub hot_module: Option<String>,
    pub kind: HirNodeKind,
    pub span: Span,
}

impl HirNode {
    /// Serialización canónica de la firma y los efectos (base de `Sig(v)` en el SMG).
    pub fn normalized_signature(&self) -> String {
        let mut out = String::new();
        match &self.kind {
            HirNodeKind::Type(t) => {
                let _ = write!(out, "type:{}=", self.id);
                match &t.base_type {
                    BaseType::Named(name) => out.push_str(name),
                    BaseType::Struct(fields) => {
                        out.push_str("struct{");
                        write_fields(fields, &mut out);
                        out.push('}');
                    }
                }
            }
            HirNodeKind::Component(c) => {
                let _ = write!(out, "component:{}{{", self.id);
                write_fields(&c.fields, &mut out);
                out.push('}');
            }
            HirNodeKind::Struct(s) => {
                let _ = write!(out, "struct:{}{{", self.id);
                write_fields(&s.fields, &mut out);
                out.push('}');
            }
            HirNodeKind::Enum(e) => {
                let _ = write!(out, "enum:{}{{", self.id);
                write_enum_variants(&e.variants, &mut out);
                out.push('}');
            }
            HirNodeKind::Function(f) => {
                let _ = write!(out, "fn:{}(", self.id);
                write_params(&f.params, &mut out);
                out.push(')');
                if let Some(ret) = &f.return_type {
                    out.push_str("->");
                    write_type_expr(ret, &mut out);
                }
                out.push(';');
                out.push_str(&f.effects.canonical_string());
            }
            HirNodeKind::System(s) => {
                let _ = write!(out, "system:{}(", self.id);
                write_params(&s.params, &mut out);
                out.push_str("|query:[");
                for (i, q) in s.query.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    let mode = match q.access {
                        AccessMode::Read => "r:",
                        AccessMode::Write => "w:",
                    };
                    out.push_str(mode);
                    out.push_str(&q.component);
                }
                out.push_str("]);");
                out.push_str(&s.effects.canonical_string());
            }
        }
        out
    }

    /// Serialización canónica de contratos y refinamientos (base de `Contract(v)` en el SMG).
    pub fn normalized_contracts(&self) -> String {
        let mut out = String::new();
        match &self.kind {
            HirNodeKind::Type(t) => {
                if let BaseType::Struct(fields) = &t.base_type {
                    for f in fields {
                        if let Some(r) = &f.ty.refinement {
                            let _ = write!(out, "field:{}:where(", f.name);
                            write_ast_expr(r, &mut out);
                            out.push_str(");");
                        }
                    }
                }
                if let Some(r) = &t.refinement {
                    out.push_str("where(");
                    write_hir_expr(r, &mut out);
                    out.push_str(");");
                }
            }
            HirNodeKind::Component(c) => {
                for f in &c.fields {
                    if let Some(r) = &f.ty.refinement {
                        let _ = write!(out, "field:{}:where(", f.name);
                        write_ast_expr(r, &mut out);
                        out.push_str(");");
                    }
                }
            }
            HirNodeKind::Struct(s) => {
                for f in &s.fields {
                    if let Some(r) = &f.ty.refinement {
                        let _ = write!(out, "field:{}:where(", f.name);
                        write_ast_expr(r, &mut out);
                        out.push_str(");");
                    }
                }
            }
            HirNodeKind::Enum(_) => {}
            HirNodeKind::Function(f) => {
                for p in &f.params {
                    if let Some(r) = &p.ty.refinement {
                        let _ = write!(out, "param:{}:where(", p.name);
                        write_ast_expr(r, &mut out);
                        out.push_str(");");
                    }
                }
                if let Some(ret) = &f.return_type {
                    if let Some(r) = &ret.refinement {
                        out.push_str("ret:where(");
                        write_ast_expr(r, &mut out);
                        out.push_str(");");
                    }
                }
                write_contracts(&f.contracts, &mut out);
            }
            HirNodeKind::System(s) => {
                for p in &s.params {
                    if let Some(r) = &p.ty.refinement {
                        let _ = write!(out, "param:{}:where(", p.name);
                        write_ast_expr(r, &mut out);
                        out.push_str(");");
                    }
                }
                write_contracts(&s.contracts, &mut out);
            }
        }
        out
    }

    /// Serialización canónica del cuerpo desazucarado (base de `Norm(v_body)` en el SMG).
    pub fn normalized_body(&self) -> String {
        let mut out = String::new();
        match &self.kind {
            HirNodeKind::Type(_)
            | HirNodeKind::Component(_)
            | HirNodeKind::Struct(_)
            | HirNodeKind::Enum(_) => {}
            HirNodeKind::Function(f) => write_block(&f.body, &mut out),
            HirNodeKind::System(s) => write_block(&s.body, &mut out),
        }
        out
    }
}

/// Variantes de nodo del HIR.
#[derive(Debug, Clone, PartialEq)]
pub enum HirNodeKind {
    Type(HirType),
    Struct(HirStruct),
    Enum(HirEnum),
    Component(HirComponent),
    Function(HirFunction),
    System(HirSystem),
}

/// Declaración `struct` en el HIR.
#[derive(Debug, Clone, PartialEq)]
pub struct HirStruct {
    pub name: String,
    pub fields: Vec<Field>,
}

/// Declaración `enum` en el HIR.
#[derive(Debug, Clone, PartialEq)]
pub struct HirEnum {
    pub name: String,
    pub variants: Vec<EnumVariant>,
}

/// Declaración `type` en el HIR.
#[derive(Debug, Clone, PartialEq)]
pub struct HirType {
    pub name: String,
    pub base_type: BaseType,
    pub refinement: Option<HirExpr>,
}

/// Declaración `component` en el HIR.
#[derive(Debug, Clone, PartialEq)]
pub struct HirComponent {
    pub name: String,
    pub fields: Vec<Field>,
}

/// Declaración `fn` en el HIR.
#[derive(Debug, Clone, PartialEq)]
pub struct HirFunction {
    pub name: String,
    pub params: Vec<Param>,
    pub return_type: Option<TypeExpr>,
    pub effects: EffectSet,
    pub contracts: Vec<HirContract>,
    pub body: HirBlock,
}

/// Declaración `system` en el HIR.
#[derive(Debug, Clone, PartialEq)]
pub struct HirSystem {
    pub name: String,
    pub params: Vec<Param>,
    pub query: Vec<QueryItem>,
    pub effects: EffectSet,
    pub contracts: Vec<HirContract>,
    pub body: HirBlock,
}

/// Cláusula de contrato en el HIR.
#[derive(Debug, Clone, PartialEq)]
pub struct HirContract {
    pub kind: ContractKind,
    pub expr: HirExpr,
    pub span: Span,
}

/// Bloque desazucarado de sentencias.
#[derive(Debug, Clone, PartialEq)]
pub struct HirBlock {
    pub stmts: Vec<HirStmt>,
    pub span: Span,
}

/// Sentencia en el HIR.
#[derive(Debug, Clone, PartialEq)]
pub struct HirStmt {
    pub kind: HirStmtKind,
    pub span: Span,
}

/// Formas desazucaradas de sentencia (sin asignaciones compuestas ni `else if` especial).
#[derive(Debug, Clone, PartialEq)]
pub enum HirStmtKind {
    Let {
        mutable: bool,
        name: String,
        ty: Option<TypeExpr>,
        value: HirExpr,
    },
    Assign {
        target: HirExpr,
        value: HirExpr,
    },
    If {
        condition: HirExpr,
        then_branch: HirBlock,
        else_branch: Option<HirBlock>,
    },
    While {
        condition: HirExpr,
        invariants: Vec<HirExpr>,
        decreases: Option<HirExpr>,
        body: HirBlock,
    },
    For {
        binding: String,
        start: HirExpr,
        end: HirExpr,
        invariants: Vec<HirExpr>,
        decreases: Option<HirExpr>,
        body: HirBlock,
    },
    ParallelFor {
        binding: String,
        iterable: String,
        body: HirBlock,
    },
    Arena {
        name: String,
        capacity: Option<HirExpr>,
        body: HirBlock,
    },
    Return(Option<HirExpr>),
    Expr(HirExpr),
}

/// Expresión en el HIR.
#[derive(Debug, Clone, PartialEq)]
pub struct HirExpr {
    pub kind: HirExprKind,
    pub span: Span,
}

/// Variantes de expresión en el HIR.
#[derive(Debug, Clone, PartialEq)]
pub enum HirExprKind {
    IntLit(i64),
    FloatLit(f64),
    BoolLit(bool),
    StringLit(String),
    Ident(String),
    Path(Vec<String>),
    Unary {
        op: UnaryOp,
        expr: Box<HirExpr>,
    },
    Binary {
        left: Box<HirExpr>,
        op: BinaryOp,
        right: Box<HirExpr>,
    },
    Call {
        callee: Box<HirExpr>,
        args: Vec<HirExpr>,
    },
    FieldAccess {
        object: Box<HirExpr>,
        field: String,
    },
    ArrayLit(Vec<HirExpr>),
    Index {
        object: Box<HirExpr>,
        index: Box<HirExpr>,
    },
    Range {
        start: Box<HirExpr>,
        end: Box<HirExpr>,
    },
    Quantifier {
        kind: QuantifierKind,
        binding: String,
        domain: Box<HirExpr>,
        body: Box<HirExpr>,
    },
    StructLit {
        path: Vec<String>,
        fields: Vec<HirStructLitField>,
    },
    Match {
        scrutinee: Box<HirExpr>,
        arms: Vec<HirMatchArm>,
    },
    Try {
        expr: Box<HirExpr>,
    },
}

/// Campo inicializado en un literal `struct` del HIR.
#[derive(Debug, Clone, PartialEq)]
pub struct HirStructLitField {
    pub name: String,
    pub value: HirExpr,
    pub span: Span,
}

/// Brazo de `match` en el HIR.
#[derive(Debug, Clone, PartialEq)]
pub struct HirMatchArm {
    pub pattern: Pattern,
    pub body: HirMatchArmBody,
    pub span: Span,
}

/// Cuerpo de un brazo de `match` en el HIR.
#[derive(Debug, Clone, PartialEq)]
pub enum HirMatchArmBody {
    Expr(HirExpr),
    Block(HirBlock),
}

// -----------------------------------------------------------------------------
// Serialización canónica (determinista, sin comentarios ni espacios)
// -----------------------------------------------------------------------------

fn write_fields(fields: &[Field], out: &mut String) {
    for (i, f) in fields.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(&f.name);
        out.push(':');
        write_type_expr(&f.ty, out);
    }
}

fn write_enum_variants(variants: &[EnumVariant], out: &mut String) {
    for (i, v) in variants.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(&v.name);
        if !v.fields.is_empty() {
            out.push('(');
            for (j, fty) in v.fields.iter().enumerate() {
                if j > 0 {
                    out.push(',');
                }
                write_type_expr(fty, out);
            }
            out.push(')');
        }
    }
}

fn write_params(params: &[Param], out: &mut String) {
    for (i, p) in params.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(&p.name);
        out.push(':');
        write_type_expr(&p.ty, out);
    }
}

fn write_type_expr(ty: &TypeExpr, out: &mut String) {
    if let Some(access) = ty.access {
        match access {
            AccessMode::Read => out.push_str("read:"),
            AccessMode::Write => out.push_str("write:"),
        }
    }
    if let Some(elem) = ty.slice_elem() {
        out.push('[');
        write_type_expr(elem, out);
        out.push(']');
    } else {
        out.push_str(&ty.name);
        if !ty.type_args.is_empty() {
            out.push('<');
            for (i, arg) in ty.type_args.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_type_expr(arg, out);
            }
            out.push('>');
        }
    }
}

fn write_contracts(contracts: &[HirContract], out: &mut String) {
    for c in contracts {
        let tag = match c.kind {
            ContractKind::Requires => "req",
            ContractKind::Ensures => "ens",
            ContractKind::Invariant => "inv",
            ContractKind::Decreases => "dec",
        };
        out.push_str(tag);
        out.push('(');
        write_hir_expr(&c.expr, out);
        out.push_str(");");
    }
}

fn write_block(block: &HirBlock, out: &mut String) {
    out.push('{');
    for stmt in &block.stmts {
        write_stmt(stmt, out);
    }
    out.push('}');
}

fn write_stmt(stmt: &HirStmt, out: &mut String) {
    match &stmt.kind {
        HirStmtKind::Let {
            mutable,
            name,
            ty,
            value,
        } => {
            out.push_str(if *mutable { "letm:" } else { "let:" });
            out.push_str(name);
            if let Some(t) = ty {
                out.push(':');
                write_type_expr(t, out);
            }
            out.push('=');
            write_hir_expr(value, out);
            out.push(';');
        }
        HirStmtKind::Assign { target, value } => {
            out.push_str("set:");
            write_hir_expr(target, out);
            out.push('=');
            write_hir_expr(value, out);
            out.push(';');
        }
        HirStmtKind::If {
            condition,
            then_branch,
            else_branch,
        } => {
            out.push_str("if(");
            write_hir_expr(condition, out);
            out.push(')');
            write_block(then_branch, out);
            if let Some(els) = else_branch {
                out.push_str("else");
                write_block(els, out);
            }
        }
        HirStmtKind::While {
            condition,
            invariants,
            decreases,
            body,
        } => {
            out.push_str("while(");
            write_hir_expr(condition, out);
            out.push(')');
            for inv in invariants {
                out.push_str("inv(");
                write_hir_expr(inv, out);
                out.push_str(");");
            }
            if let Some(dec) = decreases {
                out.push_str("dec(");
                write_hir_expr(dec, out);
                out.push_str(");");
            }
            write_block(body, out);
        }
        HirStmtKind::For {
            binding,
            start,
            end,
            invariants,
            decreases,
            body,
        } => {
            let _ = write!(out, "for({binding}:");
            write_hir_expr(start, out);
            out.push_str("..");
            write_hir_expr(end, out);
            out.push(')');
            for inv in invariants {
                out.push_str("inv(");
                write_hir_expr(inv, out);
                out.push_str(");");
            }
            if let Some(dec) = decreases {
                out.push_str("dec(");
                write_hir_expr(dec, out);
                out.push_str(");");
            }
            write_block(body, out);
        }
        HirStmtKind::ParallelFor {
            binding,
            iterable,
            body,
        } => {
            let _ = write!(out, "pfor({binding}:{iterable})");
            write_block(body, out);
        }
        HirStmtKind::Arena {
            name,
            capacity,
            body,
        } => {
            let _ = write!(out, "arena:{name}");
            if let Some(cap) = capacity {
                out.push('(');
                write_hir_expr(cap, out);
                out.push(')');
            }
            write_block(body, out);
        }
        HirStmtKind::Return(expr) => {
            out.push_str("ret");
            if let Some(e) = expr {
                out.push('(');
                write_hir_expr(e, out);
                out.push(')');
            }
            out.push(';');
        }
        HirStmtKind::Expr(expr) => {
            write_hir_expr(expr, out);
            out.push(';');
        }
    }
}

fn write_hir_expr(expr: &HirExpr, out: &mut String) {
    match &expr.kind {
        HirExprKind::IntLit(v) => {
            let _ = write!(out, "{v}");
        }
        HirExprKind::FloatLit(v) => {
            let _ = write!(out, "{v:?}");
        }
        HirExprKind::BoolLit(v) => out.push_str(if *v { "true" } else { "false" }),
        HirExprKind::StringLit(s) => {
            let _ = write!(out, "{s:?}");
        }
        HirExprKind::Ident(id) => out.push_str(id),
        HirExprKind::Path(segs) => out.push_str(&segs.join("::")),
        HirExprKind::Unary { op, expr } => {
            out.push_str(match op {
                UnaryOp::Not => "!",
                UnaryOp::Neg => "-",
            });
            out.push('(');
            write_hir_expr(expr, out);
            out.push(')');
        }
        HirExprKind::Binary { left, op, right } => {
            out.push('(');
            write_hir_expr(left, out);
            out.push_str(bin_op_tag(*op));
            write_hir_expr(right, out);
            out.push(')');
        }
        HirExprKind::Call { callee, args } => {
            write_hir_expr(callee, out);
            out.push('(');
            for (i, arg) in args.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_hir_expr(arg, out);
            }
            out.push(')');
        }
        HirExprKind::FieldAccess { object, field } => {
            write_hir_expr(object, out);
            out.push('.');
            out.push_str(field);
        }
        HirExprKind::ArrayLit(elems) => {
            out.push('[');
            for (i, elem) in elems.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_hir_expr(elem, out);
            }
            out.push(']');
        }
        HirExprKind::Index { object, index } => {
            write_hir_expr(object, out);
            out.push('[');
            write_hir_expr(index, out);
            out.push(']');
        }
        HirExprKind::Range { start, end } => {
            out.push('(');
            write_hir_expr(start, out);
            out.push_str("..");
            write_hir_expr(end, out);
            out.push(')');
        }
        HirExprKind::Quantifier {
            kind,
            binding,
            domain,
            body,
        } => {
            let q = match kind {
                QuantifierKind::ForAll => "forall",
                QuantifierKind::Exists => "exists",
            };
            let _ = write!(out, "{q}({binding}:");
            write_hir_expr(domain, out);
            out.push_str("=>");
            write_hir_expr(body, out);
            out.push(')');
        }
        HirExprKind::StructLit { path, fields } => {
            out.push_str(&path.join("::"));
            out.push('{');
            for (i, f) in fields.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                out.push_str(&f.name);
                out.push(':');
                write_hir_expr(&f.value, out);
            }
            out.push('}');
        }
        HirExprKind::Match { scrutinee, arms } => {
            out.push_str("match(");
            write_hir_expr(scrutinee, out);
            out.push_str("){");
            for (i, arm) in arms.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_pattern(&arm.pattern, out);
                out.push_str("=>");
                match &arm.body {
                    HirMatchArmBody::Expr(e) => write_hir_expr(e, out),
                    HirMatchArmBody::Block(b) => write_block(b, out),
                }
            }
            out.push('}');
        }
        HirExprKind::Try { expr } => {
            out.push_str("try(");
            write_hir_expr(expr, out);
            out.push(')');
        }
    }
}

fn write_pattern(pattern: &Pattern, out: &mut String) {
    match &pattern.kind {
        PatternKind::Wildcard => out.push('_'),
        PatternKind::BoolLit(b) => out.push_str(if *b { "true" } else { "false" }),
        PatternKind::IntLit(v) => {
            let _ = write!(out, "{v}");
        }
        PatternKind::Variant { path, bindings } => {
            out.push_str(&path.join("::"));
            if !bindings.is_empty() {
                out.push('(');
                for (i, b) in bindings.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    match &b.kind {
                        PatternBindingKind::Ident(id) => out.push_str(id),
                        PatternBindingKind::Wildcard => out.push('_'),
                    }
                }
                out.push(')');
            }
        }
    }
}

fn write_ast_expr(expr: &blodus_ast::Expr, out: &mut String) {
    use blodus_ast::ExprKind;
    match &expr.kind {
        ExprKind::IntLit(v) => {
            let _ = write!(out, "{v}");
        }
        ExprKind::FloatLit(v) => {
            let _ = write!(out, "{v:?}");
        }
        ExprKind::BoolLit(v) => out.push_str(if *v { "true" } else { "false" }),
        ExprKind::StringLit(s) => {
            let _ = write!(out, "{s:?}");
        }
        ExprKind::Ident(id) => out.push_str(id),
        ExprKind::Path(segs) => out.push_str(&segs.join("::")),
        ExprKind::Unary { op, expr } => {
            out.push_str(match op {
                UnaryOp::Not => "!",
                UnaryOp::Neg => "-",
            });
            out.push('(');
            write_ast_expr(expr, out);
            out.push(')');
        }
        ExprKind::Binary { left, op, right } => {
            out.push('(');
            write_ast_expr(left, out);
            out.push_str(bin_op_tag(*op));
            write_ast_expr(right, out);
            out.push(')');
        }
        ExprKind::Call { callee, args } => {
            write_ast_expr(callee, out);
            out.push('(');
            for (i, arg) in args.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_ast_expr(arg, out);
            }
            out.push(')');
        }
        ExprKind::FieldAccess { object, field } => {
            write_ast_expr(object, out);
            out.push('.');
            out.push_str(field);
        }
        ExprKind::ArrayLit(elems) => {
            out.push('[');
            for (i, elem) in elems.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_ast_expr(elem, out);
            }
            out.push(']');
        }
        ExprKind::Index { object, index } => {
            write_ast_expr(object, out);
            out.push('[');
            write_ast_expr(index, out);
            out.push(']');
        }
        ExprKind::Range { start, end } => {
            out.push('(');
            write_ast_expr(start, out);
            out.push_str("..");
            write_ast_expr(end, out);
            out.push(')');
        }
        ExprKind::Quantifier {
            kind,
            binding,
            domain,
            body,
        } => {
            let q = match kind {
                QuantifierKind::ForAll => "forall",
                QuantifierKind::Exists => "exists",
            };
            let _ = write!(out, "{q}({binding}:");
            write_ast_expr(domain, out);
            out.push_str("=>");
            write_ast_expr(body, out);
            out.push(')');
        }
        ExprKind::StructLit { path, fields } => {
            out.push_str(&path.join("::"));
            out.push('{');
            for (i, f) in fields.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                out.push_str(&f.name);
                out.push(':');
                write_ast_expr(&f.value, out);
            }
            out.push('}');
        }
        ExprKind::Match { scrutinee, arms } => {
            out.push_str("match(");
            write_ast_expr(scrutinee, out);
            out.push_str("){");
            for (i, arm) in arms.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_pattern(&arm.pattern, out);
                out.push_str("=>");
                match &arm.body {
                    blodus_ast::MatchArmBody::Expr(e) => write_ast_expr(e, out),
                    blodus_ast::MatchArmBody::Block(b) => {
                        out.push('{');
                        let _ = write!(out, "{}stmts", b.stmts.len());
                        out.push('}');
                    }
                }
            }
            out.push('}');
        }
        ExprKind::Try { expr } => {
            out.push_str("try(");
            write_ast_expr(expr, out);
            out.push(')');
        }
    }
}

fn bin_op_tag(op: BinaryOp) -> &'static str {
    match op {
        BinaryOp::Implies => "==>",
        BinaryOp::Or => "||",
        BinaryOp::And => "&&",
        BinaryOp::Eq => "==",
        BinaryOp::Ne => "!=",
        BinaryOp::Lt => "<",
        BinaryOp::Le => "<=",
        BinaryOp::Gt => ">",
        BinaryOp::Ge => ">=",
        BinaryOp::Add => "+",
        BinaryOp::Sub => "-",
        BinaryOp::Mul => "*",
        BinaryOp::Div => "/",
        BinaryOp::Mod => "%",
    }
}
