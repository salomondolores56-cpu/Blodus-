//! Nodos del Árbol de Sintaxis Abstracta (AST) del núcleo mínimo de Blodus.

use crate::span::Span;

/// Destino de una declaración `import`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ImportTarget {
    /// Ruta de archivo entre comillas, p. ej. `import "std/math.bld";`.
    Path(String),
    /// Ruta modular separada por `::` o `/`, p. ej. `import std::math;` o `import std/string;`.
    Module(Vec<String>),
}

/// Declaración de importación de nivel superior (`import ...;`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImportDecl {
    pub target: ImportTarget,
    pub alias: Option<String>,
    pub span: Span,
}

impl ImportDecl {
    /// Convierte el destino de importación a una ruta relativa estándar `.bld`.
    pub fn to_file_path(&self) -> String {
        match &self.target {
            ImportTarget::Path(path) => path.clone(),
            ImportTarget::Module(segments) => {
                if segments.is_empty() {
                    String::new()
                } else {
                    format!("{}.bld", segments.join("/"))
                }
            }
        }
    }
}

/// Raíz de un programa Blodus.
#[derive(Debug, Clone, PartialEq)]
pub struct Program {
    pub imports: Vec<ImportDecl>,
    pub items: Vec<Item>,
}

/// Declaración de nivel superior o dentro de un `hot_module`.
#[derive(Debug, Clone, PartialEq)]
pub enum Item {
    Fn(FnDecl),
    Type(TypeDecl),
    Struct(StructDecl),
    Enum(EnumDecl),
    Component(ComponentDecl),
    System(SystemDecl),
    HotModule(HotModuleDecl),
}

/// Declaración de estructura de datos nominal (`struct Name { ... }`).
#[derive(Debug, Clone, PartialEq)]
pub struct StructDecl {
    pub name: String,
    pub fields: Vec<Field>,
    pub span: Span,
}

/// Declaración de unión etiquetada (`enum Name { ... }`).
#[derive(Debug, Clone, PartialEq)]
pub struct EnumDecl {
    pub name: String,
    pub variants: Vec<EnumVariant>,
    pub span: Span,
}

/// Variante individual dentro de un `enum`.
#[derive(Debug, Clone, PartialEq)]
pub struct EnumVariant {
    pub name: String,
    pub fields: Vec<TypeExpr>,
    pub span: Span,
}

/// Declaración de tipo alias o struct con refinamiento opcional.
#[derive(Debug, Clone, PartialEq)]
pub struct TypeDecl {
    pub name: String,
    pub base_type: BaseType,
    pub refinement: Option<Expr>,
    pub span: Span,
}

/// Cuerpo base de una declaración `type`.
#[derive(Debug, Clone, PartialEq)]
pub enum BaseType {
    Named(String),
    Struct(Vec<Field>),
}

/// Campo dentro de un `struct` o `component`.
#[derive(Debug, Clone, PartialEq)]
pub struct Field {
    pub name: String,
    pub ty: TypeExpr,
    pub span: Span,
}

/// Modo de acceso sobre un componente o parámetro.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AccessMode {
    Read,
    Write,
}

/// Expresión de tipo con modo de acceso, argumentos de tipo y predicado de refinamiento opcionales.
#[derive(Debug, Clone, PartialEq)]
pub struct TypeExpr {
    pub access: Option<AccessMode>,
    pub name: String,
    pub elem: Option<Box<TypeExpr>>,
    pub type_args: Vec<TypeExpr>,
    pub refinement: Option<Box<Expr>>,
    pub span: Span,
}

impl TypeExpr {
    /// Devuelve el tipo de elemento si esta expresión representa un slice `[T]`.
    pub fn slice_elem(&self) -> Option<&TypeExpr> {
        self.elem.as_deref()
    }
}

/// Declaración de componente ECS en memoria contigua (SoA).
#[derive(Debug, Clone, PartialEq)]
pub struct ComponentDecl {
    pub name: String,
    pub fields: Vec<Field>,
    pub span: Span,
}

/// Módulo actualizable en caliente mediante RCU.
#[derive(Debug, Clone, PartialEq)]
pub struct HotModuleDecl {
    pub name: String,
    pub items: Vec<Item>,
    pub span: Span,
}

/// Parámetro formal de una función o sistema.
#[derive(Debug, Clone, PartialEq)]
pub struct Param {
    pub name: String,
    pub ty: TypeExpr,
    pub span: Span,
}

/// Capacidades declaradas en `uses(...)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Effects {
    None,
    List(Vec<String>),
}

/// Cláusula obligatoria de efectos `uses(...)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EffectsClause {
    pub effects: Effects,
    pub span: Span,
}

/// Tipo de cláusula de contrato formal (motor Rattle).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ContractKind {
    Requires,
    Ensures,
    Invariant,
    Decreases,
}

/// Cláusula individual de contrato formal.
#[derive(Debug, Clone, PartialEq)]
pub struct ContractClause {
    pub kind: ContractKind,
    pub expr: Expr,
    pub span: Span,
}

/// Declaración de función.
#[derive(Debug, Clone, PartialEq)]
pub struct FnDecl {
    pub name: String,
    pub params: Vec<Param>,
    pub return_type: Option<TypeExpr>,
    pub effects: EffectsClause,
    pub contracts: Vec<ContractClause>,
    pub body: Block,
    pub span: Span,
}

/// Elemento dentro de la cláusula `query: [...]` de un sistema.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QueryItem {
    pub access: AccessMode,
    pub component: String,
    pub span: Span,
}

/// Declaración de sistema ECS.
#[derive(Debug, Clone, PartialEq)]
pub struct SystemDecl {
    pub name: String,
    pub params: Vec<Param>,
    pub query: Vec<QueryItem>,
    pub effects: EffectsClause,
    pub contracts: Vec<ContractClause>,
    pub body: Block,
    pub span: Span,
}

/// Bloque de sentencias delimitado por llaves `{ ... }`.
#[derive(Debug, Clone, PartialEq)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub span: Span,
}

/// Sentencia con su ubicación en el código fuente.
#[derive(Debug, Clone, PartialEq)]
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Span,
}

/// Operador de asignación.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AssignOp {
    Assign,
    AddAssign,
    SubAssign,
    MulAssign,
    DivAssign,
}

/// Rama `else` de una sentencia condicional.
#[derive(Debug, Clone, PartialEq)]
pub enum ElseBranch {
    Block(Block),
    If(Box<Stmt>),
}

/// Formas de sentencia del núcleo mínimo.
#[derive(Debug, Clone, PartialEq)]
pub enum StmtKind {
    Let {
        mutable: bool,
        name: String,
        ty: Option<TypeExpr>,
        value: Expr,
    },
    Assign {
        target: Expr,
        op: AssignOp,
        value: Expr,
    },
    If {
        condition: Expr,
        then_branch: Block,
        else_branch: Option<ElseBranch>,
    },
    While {
        condition: Expr,
        invariants: Vec<Expr>,
        decreases: Option<Expr>,
        body: Block,
    },
    For {
        binding: String,
        start: Expr,
        end: Expr,
        invariants: Vec<Expr>,
        decreases: Option<Expr>,
        body: Block,
    },
    ParallelFor {
        binding: String,
        iterable: String,
        body: Block,
    },
    Arena {
        name: String,
        capacity: Option<Expr>,
        body: Block,
    },
    Return(Option<Expr>),
    Expr(Expr),
}

/// Operador unario.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnaryOp {
    Not,
    Neg,
}

/// Operador binario.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinaryOp {
    Implies,
    Or,
    And,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Add,
    Sub,
    Mul,
    Div,
    Mod,
}

/// Tipo de cuantificador lógico en contratos.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QuantifierKind {
    ForAll,
    Exists,
}

/// Expresión con su ubicación en el código fuente.
#[derive(Debug, Clone, PartialEq)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

/// Formas de expresión soportadas por el AST.
#[derive(Debug, Clone, PartialEq)]
pub enum ExprKind {
    IntLit(i64),
    FloatLit(f64),
    BoolLit(bool),
    StringLit(String),
    Ident(String),
    Path(Vec<String>),
    Unary {
        op: UnaryOp,
        expr: Box<Expr>,
    },
    Binary {
        left: Box<Expr>,
        op: BinaryOp,
        right: Box<Expr>,
    },
    Call {
        callee: Box<Expr>,
        args: Vec<Expr>,
    },
    FieldAccess {
        object: Box<Expr>,
        field: String,
    },
    Range {
        start: Box<Expr>,
        end: Box<Expr>,
    },
    ArrayLit(Vec<Expr>),
    Index {
        object: Box<Expr>,
        index: Box<Expr>,
    },
    Quantifier {
        kind: QuantifierKind,
        binding: String,
        domain: Box<Expr>,
        body: Box<Expr>,
    },
    StructLit {
        path: Vec<String>,
        fields: Vec<StructLitField>,
    },
    Match {
        scrutinee: Box<Expr>,
        arms: Vec<MatchArm>,
    },
    Try {
        expr: Box<Expr>,
    },
}

/// Campo inicializado en un literal de `struct`.
#[derive(Debug, Clone, PartialEq)]
pub struct StructLitField {
    pub name: String,
    pub value: Expr,
    pub span: Span,
}

/// Brazo individual de una expresión/sentencia `match`.
#[derive(Debug, Clone, PartialEq)]
pub struct MatchArm {
    pub pattern: Pattern,
    pub body: MatchArmBody,
    pub span: Span,
}

/// Cuerpo de un brazo `match`: expresión o bloque de sentencias.
#[derive(Debug, Clone, PartialEq)]
pub enum MatchArmBody {
    Expr(Expr),
    Block(Block),
}

/// Patrón en un brazo `match`.
#[derive(Debug, Clone, PartialEq)]
pub struct Pattern {
    pub kind: PatternKind,
    pub span: Span,
}

/// Formas de patrón soportadas por `match`.
#[derive(Debug, Clone, PartialEq)]
pub enum PatternKind {
    Wildcard,
    BoolLit(bool),
    IntLit(i64),
    Variant {
        path: Vec<String>,
        bindings: Vec<PatternBinding>,
    },
}

/// Binding individual en un patrón de variante `Enum::Variant(a, _)`.
#[derive(Debug, Clone, PartialEq)]
pub struct PatternBinding {
    pub kind: PatternBindingKind,
    pub span: Span,
}

/// Forma de binding en un patrón de variante.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PatternBindingKind {
    Ident(String),
    Wildcard,
}
