//! Lexer determinista para el núcleo mínimo de Blodus.

use blodus_ast::{Diagnostic, DiagnosticPhase, Span};

use crate::token::{Token, TokenKind};

/// Resultado del análisis léxico.
#[derive(Debug, Clone, PartialEq)]
pub struct LexResult {
    pub tokens: Vec<Token>,
    pub diagnostics: Vec<Diagnostic>,
}

impl LexResult {
    pub fn is_ok(&self) -> bool {
        self.diagnostics.is_empty()
    }
}

/// Tokenizador determinista con seguimiento de línea y columna (1-based).
pub struct Lexer<'a> {
    file: String,
    source: &'a str,
    bytes: &'a [u8],
    pos: usize,
    line: usize,
    col: usize,
    diagnostics: Vec<Diagnostic>,
}

impl<'a> Lexer<'a> {
    pub fn new(file: impl Into<String>, source: &'a str) -> Self {
        Self {
            file: file.into(),
            source,
            bytes: source.as_bytes(),
            pos: 0,
            line: 1,
            col: 1,
            diagnostics: Vec::new(),
        }
    }

    /// Consume toda la entrada y devuelve la secuencia de tokens terminada en `Eof`.
    pub fn tokenize(mut self) -> LexResult {
        let mut tokens = Vec::new();

        loop {
            self.skip_trivia();
            if self.is_eof() {
                let span = Span::new(&self.file, self.pos, self.pos, self.line, self.col);
                tokens.push(Token::new(TokenKind::Eof, "", span));
                break;
            }

            if let Some(tok) = self.next_token() {
                tokens.push(tok);
            }
        }

        LexResult {
            tokens,
            diagnostics: self.diagnostics,
        }
    }

    fn is_eof(&self) -> bool {
        self.pos >= self.bytes.len()
    }

    fn peek(&self) -> Option<char> {
        self.source[self.pos..].chars().next()
    }

    fn peek_byte(&self, offset: usize) -> Option<u8> {
        self.bytes.get(self.pos + offset).copied()
    }

    fn advance_char(&mut self) -> Option<char> {
        let ch = self.peek()?;
        self.pos += ch.len_utf8();
        if ch == '\n' {
            self.line += 1;
            self.col = 1;
        } else {
            self.col += 1;
        }
        Some(ch)
    }

    fn skip_trivia(&mut self) {
        while let Some(ch) = self.peek() {
            if ch == ' ' || ch == '\t' || ch == '\r' || ch == '\n' {
                self.advance_char();
            } else if ch == '/' && self.peek_byte(1) == Some(b'/') {
                // Comentario de línea
                self.advance_char();
                self.advance_char();
                while let Some(c) = self.peek() {
                    if c == '\n' {
                        break;
                    }
                    self.advance_char();
                }
            } else if ch == '/' && self.peek_byte(1) == Some(b'*') {
                // Comentario de bloque
                let start = self.pos;
                let line = self.line;
                let col = self.col;
                self.advance_char();
                self.advance_char();
                let mut closed = false;
                while !self.is_eof() {
                    if self.peek_byte(0) == Some(b'*') && self.peek_byte(1) == Some(b'/') {
                        self.advance_char();
                        self.advance_char();
                        closed = true;
                        break;
                    }
                    self.advance_char();
                }
                if !closed {
                    let span = Span::new(&self.file, start, self.pos, line, col);
                    self.diagnostics.push(Diagnostic::error(
                        DiagnosticPhase::Lexer,
                        "E1003",
                        span,
                        "Comentario de bloque sin cerrar",
                    ));
                }
            } else {
                break;
            }
        }
    }

    fn next_token(&mut self) -> Option<Token> {
        let start = self.pos;
        let line = self.line;
        let col = self.col;
        let ch = self.peek()?;

        if is_ident_start(ch) {
            return Some(self.scan_ident(start, line, col));
        }

        if ch.is_ascii_digit() {
            return Some(self.scan_number(start, line, col));
        }

        if ch == '"' {
            return self.scan_string(start, line, col);
        }

        // Operadores de 3 caracteres
        if self.source[self.pos..].starts_with("==>") {
            for _ in 0..3 {
                self.advance_char();
            }
            return Some(Token::new(
                TokenKind::Implies,
                "==>",
                Span::new(&self.file, start, self.pos, line, col),
            ));
        }

        // Operadores de 2 caracteres
        let two_char = match (ch, self.peek_byte(1).map(char::from)) {
            ('=', Some('>')) => Some((TokenKind::FatArrow, "=>")),
            ('-', Some('>')) => Some((TokenKind::Arrow, "->")),
            (':', Some(':')) => Some((TokenKind::ColonColon, "::")),
            ('.', Some('.')) => Some((TokenKind::DotDot, "..")),
            ('&', Some('&')) => Some((TokenKind::AndAnd, "&&")),
            ('|', Some('|')) => Some((TokenKind::OrOr, "||")),
            ('=', Some('=')) => Some((TokenKind::EqEq, "==")),
            ('!', Some('=')) => Some((TokenKind::BangEq, "!=")),
            ('<', Some('=')) => Some((TokenKind::LtEq, "<=")),
            ('>', Some('=')) => Some((TokenKind::GtEq, ">=")),
            ('+', Some('=')) => Some((TokenKind::PlusEq, "+=")),
            ('-', Some('=')) => Some((TokenKind::MinusEq, "-=")),
            ('*', Some('=')) => Some((TokenKind::StarEq, "*=")),
            ('/', Some('=')) => Some((TokenKind::SlashEq, "/=")),
            _ => None,
        };
        if let Some((kind, lexeme)) = two_char {
            self.advance_char();
            self.advance_char();
            return Some(Token::new(
                kind,
                lexeme,
                Span::new(&self.file, start, self.pos, line, col),
            ));
        }

        // Operadores y delimitadores de 1 carácter
        self.advance_char();
        let kind = match ch {
            '(' => TokenKind::LParen,
            ')' => TokenKind::RParen,
            '{' => TokenKind::LBrace,
            '}' => TokenKind::RBrace,
            '[' => TokenKind::LBracket,
            ']' => TokenKind::RBracket,
            ',' => TokenKind::Comma,
            ':' => TokenKind::Colon,
            ';' => TokenKind::Semi,
            '.' => TokenKind::Dot,
            '=' => TokenKind::Eq,
            '<' => TokenKind::Lt,
            '>' => TokenKind::Gt,
            '+' => TokenKind::Plus,
            '-' => TokenKind::Minus,
            '*' => TokenKind::Star,
            '/' => TokenKind::Slash,
            '%' => TokenKind::Percent,
            '!' => TokenKind::Bang,
            '?' => TokenKind::Question,
            other => {
                let span = Span::new(&self.file, start, self.pos, line, col);
                self.diagnostics.push(Diagnostic::error(
                    DiagnosticPhase::Lexer,
                    "E1001",
                    span,
                    format!("Carácter inesperado '{other}'"),
                ));
                return None;
            }
        };

        let lexeme = &self.source[start..self.pos];
        Some(Token::new(
            kind,
            lexeme,
            Span::new(&self.file, start, self.pos, line, col),
        ))
    }

    fn scan_ident(&mut self, start: usize, line: usize, col: usize) -> Token {
        while let Some(ch) = self.peek() {
            if is_ident_continue(ch) {
                self.advance_char();
            } else {
                break;
            }
        }
        let lexeme = &self.source[start..self.pos];
        // Nota: `query` se mantiene como identificador contextual para permitir `in query`
        // en sistemas ECS (Ejemplo A del RFC-0001). `self` y `result` también son identificadores.
        let kind = match lexeme {
            "import" => TokenKind::Import,
            "fn" => TokenKind::Fn,
            "type" => TokenKind::Type,
            "struct" => TokenKind::Struct,
            "enum" => TokenKind::Enum,
            "match" => TokenKind::Match,
            "component" => TokenKind::Component,
            "system" => TokenKind::System,
            "hot_module" => TokenKind::HotModule,
            "where" => TokenKind::Where,
            "uses" => TokenKind::Uses,
            "none" => TokenKind::None,
            "requires" => TokenKind::Requires,
            "ensures" => TokenKind::Ensures,
            "invariant" => TokenKind::Invariant,
            "decreases" => TokenKind::Decreases,
            "read" => TokenKind::Read,
            "write" => TokenKind::Write,
            "let" => TokenKind::Let,
            "mut" => TokenKind::Mut,
            "if" => TokenKind::If,
            "else" => TokenKind::Else,
            "parallel" => TokenKind::Parallel,
            "while" => TokenKind::While,
            "for" => TokenKind::For,
            "in" => TokenKind::In,
            "arena" => TokenKind::Arena,
            "return" => TokenKind::Return,
            "forall" => TokenKind::ForAll,
            "exists" => TokenKind::Exists,
            "true" => TokenKind::True,
            "false" => TokenKind::False,
            _ => TokenKind::Ident(lexeme.to_string()),
        };
        Token::new(
            kind,
            lexeme,
            Span::new(&self.file, start, self.pos, line, col),
        )
    }

    fn scan_number(&mut self, start: usize, line: usize, col: usize) -> Token {
        while let Some(ch) = self.peek() {
            if ch.is_ascii_digit() {
                self.advance_char();
            } else {
                break;
            }
        }

        let mut is_float = false;
        if self.peek() == Some('.') && self.peek_byte(1).is_some_and(|b| b.is_ascii_digit()) {
            is_float = true;
            self.advance_char(); // '.'
            while let Some(ch) = self.peek() {
                if ch.is_ascii_digit() {
                    self.advance_char();
                } else {
                    break;
                }
            }
        }

        let lexeme = &self.source[start..self.pos];
        let span = Span::new(&self.file, start, self.pos, line, col);

        if is_float {
            match lexeme.parse::<f64>() {
                Ok(val) => Token::new(TokenKind::FloatLit(val), lexeme, span),
                Err(_) => {
                    self.diagnostics.push(Diagnostic::error(
                        DiagnosticPhase::Lexer,
                        "E1004",
                        span.clone(),
                        format!("Literal flotante inválido '{lexeme}'"),
                    ));
                    Token::new(TokenKind::FloatLit(0.0), lexeme, span)
                }
            }
        } else {
            match lexeme.parse::<i64>() {
                Ok(val) => Token::new(TokenKind::IntLit(val), lexeme, span),
                Err(_) => {
                    self.diagnostics.push(Diagnostic::error(
                        DiagnosticPhase::Lexer,
                        "E1004",
                        span.clone(),
                        format!("Literal entero fuera de rango '{lexeme}'"),
                    ));
                    Token::new(TokenKind::IntLit(0), lexeme, span)
                }
            }
        }
    }

    fn scan_string(&mut self, start: usize, line: usize, col: usize) -> Option<Token> {
        self.advance_char(); // '"' de apertura
        let mut value = String::new();

        while let Some(ch) = self.advance_char() {
            match ch {
                '"' => {
                    let lexeme = &self.source[start..self.pos];
                    let span = Span::new(&self.file, start, self.pos, line, col);
                    return Some(Token::new(TokenKind::StringLit(value), lexeme, span));
                }
                '\\' => {
                    let escaped = match self.advance_char() {
                        Some('"') => '"',
                        Some('\\') => '\\',
                        Some('n') => '\n',
                        Some('r') => '\r',
                        Some('t') => '\t',
                        Some('0') => '\0',
                        Some(other) => {
                            let err_span =
                                Span::new(&self.file, start, self.pos, self.line, self.col);
                            self.diagnostics.push(Diagnostic::error(
                                DiagnosticPhase::Lexer,
                                "E1002",
                                err_span,
                                format!("Secuencia de escape no válida '\\{other}'"),
                            ));
                            other
                        }
                        None => {
                            let span = Span::new(&self.file, start, self.pos, line, col);
                            self.diagnostics.push(Diagnostic::error(
                                DiagnosticPhase::Lexer,
                                "E1002",
                                span,
                                "Cadena de texto sin cerrar",
                            ));
                            return None;
                        }
                    };
                    value.push(escaped);
                }
                other => value.push(other),
            }
        }

        let span = Span::new(&self.file, start, self.pos, line, col);
        self.diagnostics.push(Diagnostic::error(
            DiagnosticPhase::Lexer,
            "E1002",
            span,
            "Cadena de texto sin cerrar",
        ));
        None
    }
}

fn is_ident_start(ch: char) -> bool {
    ch.is_ascii_alphabetic() || ch == '_'
}

fn is_ident_continue(ch: char) -> bool {
    ch.is_ascii_alphanumeric() || ch == '_'
}

/// Función de conveniencia para tokenizar una cadena fuente completa.
pub fn tokenize(file: impl Into<String>, source: &str) -> LexResult {
    Lexer::new(file, source).tokenize()
}
