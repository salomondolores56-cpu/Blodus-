//! Definición de tokens producidos por el lexer de Blodus.

use blodus_ast::Span;

/// Token léxico con su clase, lexema exacto y ubicación fuente.
#[derive(Debug, Clone, PartialEq)]
pub struct Token {
    pub kind: TokenKind,
    pub lexeme: String,
    pub span: Span,
}

impl Token {
    pub fn new(kind: TokenKind, lexeme: impl Into<String>, span: Span) -> Self {
        Self {
            kind,
            lexeme: lexeme.into(),
            span,
        }
    }
}

/// Clases de token reconocidas por Blodus.
#[derive(Debug, Clone, PartialEq)]
pub enum TokenKind {
    // Palabras clave
    Import,
    Fn,
    Type,
    Struct,
    Enum,
    Match,
    Component,
    System,
    HotModule,
    Where,
    Uses,
    None,
    Requires,
    Ensures,
    Invariant,
    Decreases,
    Read,
    Write,
    Let,
    Mut,
    If,
    Else,
    Parallel,
    While,
    For,
    In,
    Arena,
    Return,
    ForAll,
    Exists,
    True,
    False,

    // Identificadores y literales
    Ident(String),
    IntLit(i64),
    FloatLit(f64),
    StringLit(String),

    // Operadores multicaracter
    Implies,    // ==>
    FatArrow,   // =>
    Arrow,      // ->
    ColonColon, // ::
    DotDot,     // ..
    AndAnd,     // &&
    OrOr,       // ||
    EqEq,       // ==
    BangEq,     // !=
    LtEq,       // <=
    GtEq,       // >=
    PlusEq,     // +=
    MinusEq,    // -=
    StarEq,     // *=
    SlashEq,    // /=

    // Delimitadores y operadores de un carácter
    LParen,   // (
    RParen,   // )
    LBrace,   // {
    RBrace,   // }
    LBracket, // [
    RBracket, // ]
    Comma,    // ,
    Colon,    // :
    Semi,     // ;
    Dot,      // .
    Eq,       // =
    Lt,       // <
    Gt,       // >
    Plus,     // +
    Minus,    // -
    Star,     // *
    Slash,    // /
    Percent,  // %
    Bang,     // !
    Question, // ?

    Eof,
}
