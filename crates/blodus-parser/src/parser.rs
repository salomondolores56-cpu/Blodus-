//! Parser recursivo descendente + Pratt con recuperación de errores para Blodus.

use blodus_ast::*;
use blodus_lexer::{tokenize, Token, TokenKind};

/// Resultado del parseo de una unidad de compilación Blodus.
#[derive(Debug, Clone, PartialEq)]
pub struct ParseResult {
    pub program: Program,
    pub diagnostics: Vec<Diagnostic>,
}

impl ParseResult {
    pub fn is_ok(&self) -> bool {
        self.diagnostics.is_empty()
    }

    pub fn into_result(self) -> Result<Program, Vec<Diagnostic>> {
        if self.diagnostics.is_empty() {
            Ok(self.program)
        } else {
            Err(self.diagnostics)
        }
    }
}

/// Tokeniza y parsea un archivo fuente Blodus completo.
pub fn parse(file: impl Into<String>, source: &str) -> ParseResult {
    let lex_res = tokenize(file, source);
    let mut parser = Parser::new(lex_res.tokens, lex_res.diagnostics);
    parser.parse_program()
}

/// Parser recursivo descendente del subconjunto EBNF de la Sección 2.
pub struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    diagnostics: Vec<Diagnostic>,
    module_stack: Vec<String>,
    current_item: Option<String>,
}

impl Parser {
    pub fn new(tokens: Vec<Token>, initial_diagnostics: Vec<Diagnostic>) -> Self {
        Self {
            tokens,
            pos: 0,
            diagnostics: initial_diagnostics,
            module_stack: Vec::new(),
            current_item: None,
        }
    }

    /// Parsea la producción raíz `Program ::= { ImportDecl | Item } ;`.
    pub fn parse_program(&mut self) -> ParseResult {
        let mut imports = Vec::new();
        let mut items = Vec::new();
        while !self.is_eof() {
            if self.check(&TokenKind::Import) {
                if let Some(imp) = self.parse_import_decl() {
                    imports.push(imp);
                } else {
                    self.synchronize_item();
                }
            } else if let Some(item) = self.parse_item() {
                items.push(item);
            } else {
                self.synchronize_item();
            }
        }
        ParseResult {
            program: Program { imports, items },
            diagnostics: std::mem::take(&mut self.diagnostics),
        }
    }

    fn parse_import_decl(&mut self) -> Option<ImportDecl> {
        let start = self.advance().span; // "import"
        let target = match self.peek_kind().clone() {
            TokenKind::StringLit(path) => {
                self.advance();
                ImportTarget::Path(path)
            }
            TokenKind::Ident(first) => {
                self.advance();
                let mut segments = vec![first];
                while self.match_kind(&TokenKind::ColonColon).is_some()
                    || self.match_kind(&TokenKind::Slash).is_some()
                {
                    let (seg, _) = self.expect_module_segment("un segmento de módulo")?;
                    segments.push(seg);
                }
                ImportTarget::Module(segments)
            }
            TokenKind::Arena => {
                let tok = self.advance();
                let mut segments = vec![tok.lexeme];
                while self.match_kind(&TokenKind::ColonColon).is_some()
                    || self.match_kind(&TokenKind::Slash).is_some()
                {
                    let (seg, _) = self.expect_module_segment("un segmento de módulo")?;
                    segments.push(seg);
                }
                ImportTarget::Module(segments)
            }
            _ => {
                let span = self.current().span.clone();
                let got = self.current_display();
                self.emit_error(
                    "E2001",
                    span,
                    format!("Se esperaba una ruta de importación o módulo, se encontró {got}"),
                );
                return None;
            }
        };

        let alias = if matches!(self.peek_kind(), TokenKind::Ident(k) if k == "as") {
            self.advance();
            let (name, _) = self.expect_ident("un alias de importación")?;
            Some(name)
        } else {
            None
        };

        let end = self.expect(&TokenKind::Semi, "';'")?.span;
        Some(ImportDecl {
            target,
            alias,
            span: start.merge(&end),
        })
    }

    // -------------------------------------------------------------------------
    // Utilidades de cursor y diagnósticos
    // -------------------------------------------------------------------------

    fn is_eof(&self) -> bool {
        matches!(self.peek_kind(), TokenKind::Eof)
    }

    fn current(&self) -> &Token {
        self.tokens
            .get(self.pos)
            .or_else(|| self.tokens.last())
            .expect("el flujo de tokens siempre contiene Eof")
    }

    fn previous(&self) -> &Token {
        if self.pos == 0 {
            self.current()
        } else {
            &self.tokens[self.pos - 1]
        }
    }

    fn peek_kind(&self) -> &TokenKind {
        &self.current().kind
    }

    fn peek_next_kind(&self) -> &TokenKind {
        self.tokens
            .get(self.pos + 1)
            .map(|t| &t.kind)
            .unwrap_or(&TokenKind::Eof)
    }

    fn advance(&mut self) -> Token {
        let tok = self.current().clone();
        if !self.is_eof() {
            self.pos += 1;
        }
        tok
    }

    fn check(&self, kind: &TokenKind) -> bool {
        self.peek_kind() == kind
    }

    fn match_kind(&mut self, kind: &TokenKind) -> Option<Token> {
        if self.check(kind) {
            Some(self.advance())
        } else {
            None
        }
    }

    fn current_node_id(&self) -> Option<String> {
        let item = self.current_item.as_deref();
        if self.module_stack.is_empty() {
            return item.map(str::to_string);
        }
        let mut parts = self.module_stack.clone();
        if let Some(name) = item {
            parts.push(name.to_string());
        }
        Some(parts.join("::"))
    }

    fn emit_error(&mut self, code: &str, span: Span, message: impl Into<String>) {
        let mut diag = Diagnostic::error(DiagnosticPhase::Parser, code, span, message);
        if let Some(node_id) = self.current_node_id() {
            diag = diag.with_node_id(node_id);
        }
        self.diagnostics.push(diag);
    }

    fn expect(&mut self, expected: &TokenKind, label: &str) -> Option<Token> {
        if self.check(expected) {
            Some(self.advance())
        } else {
            let span = self.current().span.clone();
            let got = self.current_display();
            self.emit_error(
                "E2001",
                span,
                format!("Se esperaba {label}, se encontró {got}"),
            );
            None
        }
    }

    fn expect_ident(&mut self, label: &str) -> Option<(String, Span)> {
        if let TokenKind::Ident(_) = self.peek_kind() {
            let tok = self.advance();
            if let TokenKind::Ident(name) = tok.kind {
                return Some((name, tok.span));
            }
        }
        let span = self.current().span.clone();
        let got = self.current_display();
        self.emit_error(
            "E2001",
            span,
            format!("Se esperaba {label}, se encontró {got}"),
        );
        None
    }

    fn expect_module_segment(&mut self, label: &str) -> Option<(String, Span)> {
        if matches!(self.peek_kind(), TokenKind::Ident(_) | TokenKind::Arena) {
            let tok = self.advance();
            return Some((tok.lexeme, tok.span));
        }
        let span = self.current().span.clone();
        let got = self.current_display();
        self.emit_error(
            "E2001",
            span,
            format!("Se esperaba {label}, se encontró {got}"),
        );
        None
    }

    fn current_display(&self) -> String {
        if self.is_eof() {
            "EOF".to_string()
        } else {
            format!("'{}'", self.current().lexeme)
        }
    }

    fn is_item_start(kind: &TokenKind) -> bool {
        matches!(
            kind,
            TokenKind::Import
                | TokenKind::Fn
                | TokenKind::Type
                | TokenKind::Struct
                | TokenKind::Enum
                | TokenKind::Component
                | TokenKind::System
                | TokenKind::HotModule
        )
    }

    fn is_stmt_start(kind: &TokenKind) -> bool {
        matches!(
            kind,
            TokenKind::Let
                | TokenKind::If
                | TokenKind::While
                | TokenKind::For
                | TokenKind::Parallel
                | TokenKind::Match
                | TokenKind::Arena
                | TokenKind::Return
        )
    }

    fn is_query_clause_start(&self) -> bool {
        matches!(self.peek_kind(), TokenKind::Ident(name) if name == "query")
            && matches!(self.peek_next_kind(), TokenKind::Colon)
    }

    fn synchronize_item(&mut self) {
        if !self.is_eof() {
            self.advance();
        }
        while !self.is_eof() {
            if Self::is_item_start(self.peek_kind()) || self.check(&TokenKind::RBrace) {
                return;
            }
            self.advance();
        }
    }

    fn synchronize_stmt(&mut self) {
        if !self.is_eof() && !self.check(&TokenKind::RBrace) {
            let tok = self.advance();
            if tok.kind == TokenKind::Semi {
                return;
            }
        }
        while !self.is_eof() {
            if self.check(&TokenKind::Semi) {
                self.advance();
                return;
            }
            if self.check(&TokenKind::RBrace)
                || Self::is_stmt_start(self.peek_kind())
                || Self::is_item_start(self.peek_kind())
            {
                return;
            }
            self.advance();
        }
    }

    // -------------------------------------------------------------------------
    // Items
    // -------------------------------------------------------------------------

    fn parse_item(&mut self) -> Option<Item> {
        let prev_item = self.current_item.take();
        let result = match self.peek_kind() {
            TokenKind::Fn => self.parse_fn_decl().map(Item::Fn),
            TokenKind::Type => self.parse_type_decl().map(Item::Type),
            TokenKind::Struct => self.parse_struct_decl().map(Item::Struct),
            TokenKind::Enum => self.parse_enum_decl().map(Item::Enum),
            TokenKind::Component => self.parse_component_decl().map(Item::Component),
            TokenKind::System => self.parse_system_decl().map(Item::System),
            TokenKind::HotModule => self.parse_hot_module_decl().map(Item::HotModule),
            _ => {
                let span = self.current().span.clone();
                let got = self.current_display();
                self.emit_error(
                    "E2001",
                    span,
                    format!(
                        "Se esperaba una declaración ('fn', 'type', 'struct', 'enum', 'component', 'system' o 'hot_module'), se encontró {got}"
                    ),
                );
                None
            }
        };
        self.current_item = prev_item;
        result
    }

    fn parse_type_decl(&mut self) -> Option<TypeDecl> {
        let start = self.advance().span; // "type"
        let (name, _) = self.expect_ident("un nombre de tipo")?;
        self.current_item = Some(name.clone());

        self.expect(&TokenKind::Eq, "'='")?;

        let base_type = if self.match_kind(&TokenKind::Struct).is_some() {
            self.expect(&TokenKind::LBrace, "'{'")?;
            let fields = self.parse_field_list(&TokenKind::RBrace);
            self.expect(&TokenKind::RBrace, "'}'")?;
            BaseType::Struct(fields)
        } else {
            let (base_name, _) = self.expect_ident("un tipo base o 'struct'")?;
            BaseType::Named(base_name)
        };

        let refinement = if self.match_kind(&TokenKind::Where).is_some() {
            Some(self.parse_expr()?)
        } else {
            None
        };

        let end = self.expect(&TokenKind::Semi, "';'")?.span;
        Some(TypeDecl {
            name,
            base_type,
            refinement,
            span: start.merge(&end),
        })
    }

    fn parse_struct_decl(&mut self) -> Option<StructDecl> {
        let start = self.advance().span; // "struct"
        let (name, _) = self.expect_ident("un nombre de struct")?;
        self.current_item = Some(name.clone());

        self.expect(&TokenKind::LBrace, "'{'")?;
        let fields = self.parse_field_list(&TokenKind::RBrace);
        let end = self.expect(&TokenKind::RBrace, "'}'")?.span;

        Some(StructDecl {
            name,
            fields,
            span: start.merge(&end),
        })
    }

    fn parse_enum_decl(&mut self) -> Option<EnumDecl> {
        let start = self.advance().span; // "enum"
        let (name, _) = self.expect_ident("un nombre de enum")?;
        self.current_item = Some(name.clone());

        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut variants = Vec::new();
        while !self.check(&TokenKind::RBrace) && !self.is_eof() {
            let Some((v_name, v_start)) = self.expect_ident("un nombre de variante") else {
                break;
            };
            let mut fields = Vec::new();
            let mut v_end = v_start.clone();
            if self.match_kind(&TokenKind::LParen).is_some() {
                while !self.check(&TokenKind::RParen) && !self.is_eof() {
                    let Some(ty) = self.parse_type_expr() else {
                        break;
                    };
                    fields.push(ty);
                    if self.match_kind(&TokenKind::Comma).is_none() {
                        break;
                    }
                }
                v_end = self
                    .expect(&TokenKind::RParen, "')'")
                    .map(|t| t.span)
                    .unwrap_or_else(|| self.previous().span.clone());
            }
            variants.push(EnumVariant {
                name: v_name,
                fields,
                span: v_start.merge(&v_end),
            });
            if self.match_kind(&TokenKind::Comma).is_none() {
                break;
            }
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?.span;

        Some(EnumDecl {
            name,
            variants,
            span: start.merge(&end),
        })
    }

    fn parse_component_decl(&mut self) -> Option<ComponentDecl> {
        let start = self.advance().span; // "component"
        let (name, _) = self.expect_ident("un nombre de componente")?;
        self.current_item = Some(name.clone());

        self.expect(&TokenKind::LBrace, "'{'")?;
        let fields = self.parse_field_list(&TokenKind::RBrace);
        let end = self.expect(&TokenKind::RBrace, "'}'")?.span;

        Some(ComponentDecl {
            name,
            fields,
            span: start.merge(&end),
        })
    }

    fn parse_hot_module_decl(&mut self) -> Option<HotModuleDecl> {
        let start = self.advance().span; // "hot_module"
        let (name, _) = self.expect_module_segment("un nombre de módulo")?;
        self.module_stack.push(name.clone());

        let result = (|| {
            self.expect(&TokenKind::LBrace, "'{'")?;
            let mut items = Vec::new();
            while !self.check(&TokenKind::RBrace) && !self.is_eof() {
                if let Some(item) = self.parse_item() {
                    items.push(item);
                } else {
                    self.synchronize_item();
                }
            }
            let end = self.expect(&TokenKind::RBrace, "'}'")?.span;
            Some(HotModuleDecl {
                name,
                items,
                span: start.merge(&end),
            })
        })();

        self.module_stack.pop();
        result
    }

    fn parse_field_list(&mut self, terminator: &TokenKind) -> Vec<Field> {
        let mut fields = Vec::new();
        while !self.check(terminator) && !self.is_eof() {
            let Some((field_name, field_start)) = self.expect_ident("un nombre de campo") else {
                break;
            };
            if self.expect(&TokenKind::Colon, "':'").is_none() {
                break;
            }
            let Some(ty) = self.parse_type_expr() else {
                break;
            };
            let span = field_start.merge(&ty.span);
            fields.push(Field {
                name: field_name,
                ty,
                span,
            });
            if self.match_kind(&TokenKind::Comma).is_none() {
                break;
            }
        }
        fields
    }

    fn parse_fn_decl(&mut self) -> Option<FnDecl> {
        let start = self.advance().span; // "fn"
        let (name, _) = self.expect_ident("un nombre de función")?;
        self.current_item = Some(name.clone());

        self.expect(&TokenKind::LParen, "'('")?;
        let params = self.parse_param_list();
        self.expect(&TokenKind::RParen, "')'")?;

        let return_type = if self.match_kind(&TokenKind::Arrow).is_some() {
            Some(self.parse_type_expr()?)
        } else {
            None
        };

        let effects = self.parse_effects_clause();
        let contracts = self.parse_contract_clauses();
        let body = self.parse_block()?;
        let span = start.merge(&body.span);

        Some(FnDecl {
            name,
            params,
            return_type,
            effects,
            contracts,
            body,
            span,
        })
    }

    fn parse_system_decl(&mut self) -> Option<SystemDecl> {
        let start = self.advance().span; // "system"
        let (name, _) = self.expect_ident("un nombre de sistema")?;
        self.current_item = Some(name.clone());

        self.expect(&TokenKind::LParen, "'('")?;

        let mut params = Vec::new();
        while !self.check(&TokenKind::RParen) && !self.is_eof() {
            if self.is_query_clause_start() {
                break;
            }
            let param = self.parse_param()?;
            params.push(param);
            if self.match_kind(&TokenKind::Comma).is_some() {
                continue;
            }
            if !self.check(&TokenKind::RParen) {
                let span = self.current().span.clone();
                let got = self.current_display();
                self.emit_error(
                    "E2001",
                    span,
                    format!("Se esperaba ',' o ')', se encontró {got}"),
                );
                break;
            }
        }

        let query = if self.is_query_clause_start() {
            self.advance(); // "query"
            self.expect(&TokenKind::Colon, "':'")?;
            self.expect(&TokenKind::LBracket, "'['")?;
            let items = self.parse_query_list();
            self.expect(&TokenKind::RBracket, "']'")?;
            self.match_kind(&TokenKind::Comma);
            items
        } else {
            let span = self.current().span.clone();
            self.emit_error(
                "E2005",
                span,
                "La declaración 'system' requiere una cláusula 'query: [...]'",
            );
            Vec::new()
        };

        self.expect(&TokenKind::RParen, "')'")?;

        let effects = self.parse_effects_clause();
        let contracts = self.parse_contract_clauses();
        let body = self.parse_block()?;
        let span = start.merge(&body.span);

        Some(SystemDecl {
            name,
            params,
            query,
            effects,
            contracts,
            body,
            span,
        })
    }

    fn parse_param_list(&mut self) -> Vec<Param> {
        let mut params = Vec::new();
        while !self.check(&TokenKind::RParen) && !self.is_eof() {
            let Some(param) = self.parse_param() else {
                break;
            };
            params.push(param);
            if self.match_kind(&TokenKind::Comma).is_none() {
                break;
            }
        }
        params
    }

    fn parse_param(&mut self) -> Option<Param> {
        let (name, start) = self.expect_ident("un nombre de parámetro")?;
        self.expect(&TokenKind::Colon, "':'")?;
        let ty = self.parse_type_expr()?;
        let span = start.merge(&ty.span);
        Some(Param { name, ty, span })
    }

    fn parse_query_list(&mut self) -> Vec<QueryItem> {
        let mut items = Vec::new();
        while !self.check(&TokenKind::RBracket) && !self.is_eof() {
            let access = if self.match_kind(&TokenKind::Read).is_some() {
                AccessMode::Read
            } else if self.match_kind(&TokenKind::Write).is_some() {
                AccessMode::Write
            } else {
                let span = self.current().span.clone();
                let got = self.current_display();
                self.emit_error(
                    "E2001",
                    span,
                    format!("Se esperaba 'read' o 'write' en 'query', se encontró {got}"),
                );
                while !self.check(&TokenKind::Comma)
                    && !self.check(&TokenKind::RBracket)
                    && !self.is_eof()
                {
                    self.advance();
                }
                if self.match_kind(&TokenKind::Comma).is_none() {
                    break;
                }
                continue;
            };
            let start = self.previous().span.clone();
            let Some((component, end)) = self.expect_ident("un nombre de componente") else {
                break;
            };
            items.push(QueryItem {
                access,
                component,
                span: start.merge(&end),
            });
            if self.match_kind(&TokenKind::Comma).is_none() {
                break;
            }
        }
        items
    }

    fn parse_effects_clause(&mut self) -> EffectsClause {
        let Some(uses_tok) = self.match_kind(&TokenKind::Uses) else {
            let span = self.current().span.clone();
            self.emit_error(
                "E2002",
                span.clone(),
                "Falta la cláusula obligatoria de efectos 'uses(...)'",
            );
            return EffectsClause {
                effects: Effects::None,
                span,
            };
        };

        let start = uses_tok.span;
        if self.expect(&TokenKind::LParen, "'('").is_none() {
            return EffectsClause {
                effects: Effects::None,
                span: start,
            };
        }

        let effects = if self.match_kind(&TokenKind::None).is_some() {
            if self.check(&TokenKind::Comma) {
                let comma_span = self.advance().span;
                self.emit_error(
                    "E2003",
                    comma_span,
                    "'uses(none)' no puede combinarse con otros efectos",
                );
                // Recuperación: descartar efectos adicionales hasta ')'
                while !self.check(&TokenKind::RParen) && !self.is_eof() {
                    self.advance();
                }
            }
            Effects::None
        } else {
            let mut list = Vec::new();
            while !self.check(&TokenKind::RParen) && !self.is_eof() {
                let Some((eff, _)) = self.expect_ident("un nombre de efecto o 'none'") else {
                    while !self.check(&TokenKind::Comma)
                        && !self.check(&TokenKind::RParen)
                        && !self.is_eof()
                    {
                        self.advance();
                    }
                    if self.match_kind(&TokenKind::Comma).is_none() {
                        break;
                    }
                    continue;
                };
                list.push(eff);
                if self.match_kind(&TokenKind::Comma).is_none() {
                    break;
                }
            }
            if list.is_empty() {
                let span = self.current().span.clone();
                self.emit_error(
                    "E2002",
                    span,
                    "La cláusula 'uses(...)' debe indicar 'none' o al menos un efecto",
                );
            }
            Effects::List(list)
        };

        let end = self
            .expect(&TokenKind::RParen, "')'")
            .map(|t| t.span)
            .unwrap_or_else(|| self.previous().span.clone());

        EffectsClause {
            effects,
            span: start.merge(&end),
        }
    }

    fn parse_contract_clauses(&mut self) -> Vec<ContractClause> {
        let mut clauses = Vec::new();
        loop {
            let kind = match self.peek_kind() {
                TokenKind::Requires => ContractKind::Requires,
                TokenKind::Ensures => ContractKind::Ensures,
                TokenKind::Invariant => ContractKind::Invariant,
                TokenKind::Decreases => ContractKind::Decreases,
                _ => break,
            };
            let start = self.advance().span;
            let Some(expr) = self.parse_expr_no_struct() else {
                break;
            };
            let span = start.merge(&expr.span);
            clauses.push(ContractClause { kind, expr, span });
        }
        clauses
    }

    fn parse_type_expr(&mut self) -> Option<TypeExpr> {
        let mut start_span: Option<Span> = None;
        let access = if let Some(tok) = self.match_kind(&TokenKind::Read) {
            start_span = Some(tok.span);
            Some(AccessMode::Read)
        } else if let Some(tok) = self.match_kind(&TokenKind::Write) {
            start_span = Some(tok.span);
            Some(AccessMode::Write)
        } else {
            None
        };

        let (name, elem, type_args, mut span) =
            if let Some(lbracket) = self.match_kind(&TokenKind::LBracket) {
                let inner = self.parse_type_expr()?;
                let rbracket = self.expect(&TokenKind::RBracket, "']'")?.span;
                let name = format!("[{}]", inner.name);
                let span = start_span
                    .unwrap_or_else(|| lbracket.span.clone())
                    .merge(&rbracket);
                (name, Some(Box::new(inner)), Vec::new(), span)
            } else {
                let (name, name_span) = self.expect_ident("un tipo")?;
                let mut span = start_span.map(|s| s.merge(&name_span)).unwrap_or(name_span);
                let mut type_args = Vec::new();
                if self.match_kind(&TokenKind::Lt).is_some() {
                    while !self.check(&TokenKind::Gt) && !self.is_eof() {
                        type_args.push(self.parse_type_expr()?);
                        if self.match_kind(&TokenKind::Comma).is_none() {
                            break;
                        }
                    }
                    let gt_span = self.expect(&TokenKind::Gt, "'>'")?.span;
                    span = span.merge(&gt_span);
                }
                (name, None, type_args, span)
            };

        let refinement = if self.match_kind(&TokenKind::Where).is_some() {
            let expr = self.parse_expr()?;
            span = span.merge(&expr.span);
            Some(Box::new(expr))
        } else {
            None
        };

        Some(TypeExpr {
            access,
            name,
            elem,
            type_args,
            refinement,
            span,
        })
    }

    // -------------------------------------------------------------------------
    // Bloques y sentencias
    // -------------------------------------------------------------------------

    fn parse_block(&mut self) -> Option<Block> {
        let start = self.expect(&TokenKind::LBrace, "'{'")?.span;
        let mut stmts = Vec::new();
        while !self.check(&TokenKind::RBrace) && !self.is_eof() {
            if let Some(stmt) = self.parse_stmt() {
                stmts.push(stmt);
            } else {
                self.synchronize_stmt();
            }
        }
        let end = self.expect(&TokenKind::RBrace, "'}'")?.span;
        Some(Block {
            stmts,
            span: start.merge(&end),
        })
    }

    fn parse_stmt(&mut self) -> Option<Stmt> {
        match self.peek_kind() {
            TokenKind::Let => self.parse_let_stmt(),
            TokenKind::If => self.parse_if_stmt(),
            TokenKind::While => self.parse_while_stmt(),
            TokenKind::For => self.parse_for_stmt(),
            TokenKind::Parallel => self.parse_parallel_for_stmt(),
            TokenKind::Match => {
                let expr = self.parse_match_expr()?;
                let end = if let Some(semi) = self.match_kind(&TokenKind::Semi) {
                    semi.span
                } else {
                    expr.span.clone()
                };
                let span = expr.span.merge(&end);
                Some(Stmt {
                    kind: StmtKind::Expr(expr),
                    span,
                })
            }
            TokenKind::Arena if !matches!(self.peek_next_kind(), TokenKind::ColonColon) => {
                self.parse_arena_stmt()
            }
            TokenKind::Return => self.parse_return_stmt(),
            _ => self.parse_assign_or_expr_stmt(),
        }
    }

    fn parse_loop_clauses(&mut self) -> Option<(Vec<Expr>, Option<Expr>)> {
        let mut invariants = Vec::new();
        let mut decreases: Option<Expr> = None;
        loop {
            if self.match_kind(&TokenKind::Invariant).is_some() {
                invariants.push(self.parse_expr_no_struct()?);
            } else if let Some(dec_tok) = self.match_kind(&TokenKind::Decreases) {
                let dec_expr = self.parse_expr_no_struct()?;
                if decreases.is_some() {
                    self.emit_error(
                        "E2001",
                        dec_tok.span.merge(&dec_expr.span),
                        "Un bucle solo puede declarar una cláusula 'decreases'",
                    );
                } else {
                    decreases = Some(dec_expr);
                }
            } else {
                break;
            }
        }
        Some((invariants, decreases))
    }

    fn parse_while_stmt(&mut self) -> Option<Stmt> {
        let start = self.advance().span; // "while"
        let condition = self.parse_expr_no_struct()?;
        let (invariants, decreases) = self.parse_loop_clauses()?;
        let body = self.parse_block()?;
        let span = start.merge(&body.span);
        Some(Stmt {
            kind: StmtKind::While {
                condition,
                invariants,
                decreases,
                body,
            },
            span,
        })
    }

    fn parse_for_stmt(&mut self) -> Option<Stmt> {
        let start_tok = self.advance().span; // "for"
        let (binding, _) = self.expect_ident("una variable de iteración")?;
        self.expect(&TokenKind::In, "'in'")?;
        let range_expr = self.parse_expr_no_struct()?;
        let ExprKind::Range { start, end } = range_expr.kind else {
            self.emit_error(
                "E2001",
                range_expr.span,
                "Se esperaba un rango '<inicio>..<fin>' en el bucle 'for'",
            );
            return None;
        };
        let (invariants, decreases) = self.parse_loop_clauses()?;
        let body = self.parse_block()?;
        let span = start_tok.merge(&body.span);
        Some(Stmt {
            kind: StmtKind::For {
                binding,
                start: *start,
                end: *end,
                invariants,
                decreases,
                body,
            },
            span,
        })
    }

    fn parse_let_stmt(&mut self) -> Option<Stmt> {
        let start = self.advance().span; // "let"
        let mutable = self.match_kind(&TokenKind::Mut).is_some();
        let (name, _) = self.expect_ident("un nombre de variable")?;
        let ty = if self.match_kind(&TokenKind::Colon).is_some() {
            Some(self.parse_type_expr()?)
        } else {
            None
        };
        self.expect(&TokenKind::Eq, "'='")?;
        let value = self.parse_expr()?;
        let end = self.expect(&TokenKind::Semi, "';'")?.span;
        Some(Stmt {
            kind: StmtKind::Let {
                mutable,
                name,
                ty,
                value,
            },
            span: start.merge(&end),
        })
    }

    fn parse_if_stmt(&mut self) -> Option<Stmt> {
        let start = self.advance().span; // "if"
        let condition = self.parse_expr_no_struct()?;
        let then_branch = self.parse_block()?;
        let mut end = then_branch.span.clone();

        let else_branch = if self.match_kind(&TokenKind::Else).is_some() {
            if self.check(&TokenKind::If) {
                let nested = self.parse_if_stmt()?;
                end = nested.span.clone();
                Some(ElseBranch::If(Box::new(nested)))
            } else {
                let block = self.parse_block()?;
                end = block.span.clone();
                Some(ElseBranch::Block(block))
            }
        } else {
            None
        };

        Some(Stmt {
            kind: StmtKind::If {
                condition,
                then_branch,
                else_branch,
            },
            span: start.merge(&end),
        })
    }

    fn parse_parallel_for_stmt(&mut self) -> Option<Stmt> {
        let start = self.advance().span; // "parallel"
        self.expect(&TokenKind::For, "'for'")?;
        let (binding, _) = self.expect_ident("una variable de iteración")?;
        self.expect(&TokenKind::In, "'in'")?;
        let (iterable, _) = self.expect_ident("una colección o query")?;
        let body = self.parse_block()?;
        let span = start.merge(&body.span);
        Some(Stmt {
            kind: StmtKind::ParallelFor {
                binding,
                iterable,
                body,
            },
            span,
        })
    }

    fn parse_arena_stmt(&mut self) -> Option<Stmt> {
        let start = self.advance().span; // "arena"
        let (name, _) = self.expect_ident("un nombre de arena")?;
        let capacity = if self.match_kind(&TokenKind::LParen).is_some() {
            let cap = self.parse_expr_no_struct()?;
            self.expect(&TokenKind::RParen, "')'")?;
            Some(cap)
        } else {
            None
        };
        let body = self.parse_block()?;
        let span = start.merge(&body.span);
        Some(Stmt {
            kind: StmtKind::Arena {
                name,
                capacity,
                body,
            },
            span,
        })
    }

    fn parse_return_stmt(&mut self) -> Option<Stmt> {
        let start = self.advance().span; // "return"
        let expr = if self.check(&TokenKind::Semi) {
            None
        } else {
            Some(self.parse_expr()?)
        };
        let end = self.expect(&TokenKind::Semi, "';'")?.span;
        Some(Stmt {
            kind: StmtKind::Return(expr),
            span: start.merge(&end),
        })
    }

    fn parse_assign_or_expr_stmt(&mut self) -> Option<Stmt> {
        let lhs = self.parse_expr()?;
        let assign_op = match self.peek_kind() {
            TokenKind::Eq => Some(AssignOp::Assign),
            TokenKind::PlusEq => Some(AssignOp::AddAssign),
            TokenKind::MinusEq => Some(AssignOp::SubAssign),
            TokenKind::StarEq => Some(AssignOp::MulAssign),
            TokenKind::SlashEq => Some(AssignOp::DivAssign),
            _ => None,
        };

        if let Some(op) = assign_op {
            self.advance();
            if !matches!(
                lhs.kind,
                ExprKind::Ident(_) | ExprKind::FieldAccess { .. } | ExprKind::Index { .. }
            ) {
                self.emit_error(
                    "E2004",
                    lhs.span.clone(),
                    "El destino de la asignación debe ser un identificador, un acceso a campo o una indexación",
                );
            }
            let value = self.parse_expr()?;
            let end = self.expect(&TokenKind::Semi, "';'")?.span;
            let span = lhs.span.merge(&end);
            Some(Stmt {
                kind: StmtKind::Assign {
                    target: lhs,
                    op,
                    value,
                },
                span,
            })
        } else {
            let end = self.expect(&TokenKind::Semi, "';'")?.span;
            let span = lhs.span.merge(&end);
            Some(Stmt {
                kind: StmtKind::Expr(lhs),
                span,
            })
        }
    }

    // -------------------------------------------------------------------------
    // Expresiones (Pratt parser)
    // -------------------------------------------------------------------------

    fn parse_expr(&mut self) -> Option<Expr> {
        self.parse_expr_bp(0, true)
    }

    fn parse_expr_no_struct(&mut self) -> Option<Expr> {
        self.parse_expr_bp(0, false)
    }

    fn parse_expr_bp(&mut self, min_bp: u8, allow_struct_lit: bool) -> Option<Expr> {
        let mut lhs = self.parse_prefix_expr(allow_struct_lit)?;

        loop {
            // Operadores postfijos (máxima precedencia)
            match self.peek_kind() {
                TokenKind::LParen => {
                    if 17 < min_bp {
                        break;
                    }
                    self.advance(); // '('
                    let mut args = Vec::new();
                    while !self.check(&TokenKind::RParen) && !self.is_eof() {
                        args.push(self.parse_expr()?);
                        if self.match_kind(&TokenKind::Comma).is_none() {
                            break;
                        }
                    }
                    let end = self.expect(&TokenKind::RParen, "')'")?.span;
                    let span = lhs.span.merge(&end);
                    lhs = Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(lhs),
                            args,
                        },
                        span,
                    };
                    continue;
                }
                TokenKind::Dot => {
                    if 17 < min_bp {
                        break;
                    }
                    self.advance(); // '.'
                    let (field, end) = self.expect_ident("un nombre de campo")?;
                    let span = lhs.span.merge(&end);
                    lhs = Expr {
                        kind: ExprKind::FieldAccess {
                            object: Box::new(lhs),
                            field,
                        },
                        span,
                    };
                    continue;
                }
                TokenKind::LBracket => {
                    if 17 < min_bp {
                        break;
                    }
                    self.advance(); // '['
                    let index = self.parse_expr()?;
                    let end = self.expect(&TokenKind::RBracket, "']'")?.span;
                    let span = lhs.span.merge(&end);
                    lhs = Expr {
                        kind: ExprKind::Index {
                            object: Box::new(lhs),
                            index: Box::new(index),
                        },
                        span,
                    };
                    continue;
                }
                TokenKind::Question => {
                    if 17 < min_bp {
                        break;
                    }
                    let end = self.advance().span; // '?'
                    let span = lhs.span.merge(&end);
                    lhs = Expr {
                        kind: ExprKind::Try {
                            expr: Box::new(lhs),
                        },
                        span,
                    };
                    continue;
                }
                _ => {}
            }

            if self.check(&TokenKind::DotDot) {
                let (l_bp, r_bp) = (2u8, 3u8);
                if l_bp < min_bp {
                    break;
                }
                self.advance();
                let rhs = self.parse_expr_bp(r_bp, allow_struct_lit)?;
                let span = lhs.span.merge(&rhs.span);
                lhs = Expr {
                    kind: ExprKind::Range {
                        start: Box::new(lhs),
                        end: Box::new(rhs),
                    },
                    span,
                };
                continue;
            }

            // Operadores binarios infijos
            let Some((op, l_bp, r_bp)) = Self::infix_binding_power(self.peek_kind()) else {
                break;
            };
            if l_bp < min_bp {
                break;
            }
            self.advance();
            let rhs = self.parse_expr_bp(r_bp, allow_struct_lit)?;
            let span = lhs.span.merge(&rhs.span);
            lhs = Expr {
                kind: ExprKind::Binary {
                    left: Box::new(lhs),
                    op,
                    right: Box::new(rhs),
                },
                span,
            };
        }

        Some(lhs)
    }

    fn parse_prefix_expr(&mut self, allow_struct_lit: bool) -> Option<Expr> {
        let tok = self.current().clone();
        match tok.kind {
            TokenKind::Match => self.parse_match_expr(),
            TokenKind::ForAll | TokenKind::Exists => {
                let kind = if tok.kind == TokenKind::ForAll {
                    QuantifierKind::ForAll
                } else {
                    QuantifierKind::Exists
                };
                self.advance();
                let (binding, _) = self.expect_ident("una variable cuantificada")?;
                self.expect(&TokenKind::In, "'in'")?;
                let domain = self.parse_expr_no_struct()?;
                self.expect(&TokenKind::FatArrow, "'=>'")?;
                let body = self.parse_expr_bp(0, allow_struct_lit)?;
                let span = tok.span.merge(&body.span);
                Some(Expr {
                    kind: ExprKind::Quantifier {
                        kind,
                        binding,
                        domain: Box::new(domain),
                        body: Box::new(body),
                    },
                    span,
                })
            }
            TokenKind::Bang => {
                self.advance();
                let expr = self.parse_expr_bp(15, allow_struct_lit)?;
                let span = tok.span.merge(&expr.span);
                Some(Expr {
                    kind: ExprKind::Unary {
                        op: UnaryOp::Not,
                        expr: Box::new(expr),
                    },
                    span,
                })
            }
            TokenKind::Minus => {
                self.advance();
                let expr = self.parse_expr_bp(15, allow_struct_lit)?;
                let span = tok.span.merge(&expr.span);
                Some(Expr {
                    kind: ExprKind::Unary {
                        op: UnaryOp::Neg,
                        expr: Box::new(expr),
                    },
                    span,
                })
            }
            TokenKind::LParen => {
                self.advance();
                let inner = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "')'")?.span;
                Some(Expr {
                    kind: inner.kind,
                    span: tok.span.merge(&end),
                })
            }
            TokenKind::LBracket => {
                self.advance();
                let mut elems = Vec::new();
                while !self.check(&TokenKind::RBracket) && !self.is_eof() {
                    elems.push(self.parse_expr()?);
                    if self.match_kind(&TokenKind::Comma).is_none() {
                        break;
                    }
                }
                let end = self.expect(&TokenKind::RBracket, "']'")?.span;
                Some(Expr {
                    kind: ExprKind::ArrayLit(elems),
                    span: tok.span.merge(&end),
                })
            }
            TokenKind::IntLit(val) => {
                self.advance();
                Some(Expr {
                    kind: ExprKind::IntLit(val),
                    span: tok.span,
                })
            }
            TokenKind::FloatLit(val) => {
                self.advance();
                Some(Expr {
                    kind: ExprKind::FloatLit(val),
                    span: tok.span,
                })
            }
            TokenKind::True => {
                self.advance();
                Some(Expr {
                    kind: ExprKind::BoolLit(true),
                    span: tok.span,
                })
            }
            TokenKind::False => {
                self.advance();
                Some(Expr {
                    kind: ExprKind::BoolLit(false),
                    span: tok.span,
                })
            }
            TokenKind::StringLit(val) => {
                self.advance();
                Some(Expr {
                    kind: ExprKind::StringLit(val),
                    span: tok.span,
                })
            }
            TokenKind::Ident(first) => {
                self.advance();
                let mut end = tok.span.clone();
                let mut path = vec![first.clone()];
                let is_path = self.check(&TokenKind::ColonColon);
                if is_path {
                    while self.match_kind(&TokenKind::ColonColon).is_some() {
                        let (seg, seg_span) = self.expect_ident("un segmento de ruta")?;
                        end = seg_span;
                        path.push(seg);
                    }
                }

                if allow_struct_lit && self.check(&TokenKind::LBrace) {
                    self.advance(); // '{'
                    let mut fields = Vec::new();
                    while !self.check(&TokenKind::RBrace) && !self.is_eof() {
                        let (field_name, field_start) = self.expect_ident("un nombre de campo")?;
                        self.expect(&TokenKind::Colon, "':'")?;
                        let value = self.parse_expr()?;
                        let field_span = field_start.merge(&value.span);
                        fields.push(StructLitField {
                            name: field_name,
                            value,
                            span: field_span,
                        });
                        if self.match_kind(&TokenKind::Comma).is_none() {
                            break;
                        }
                    }
                    let brace_end = self.expect(&TokenKind::RBrace, "'}'")?.span;
                    Some(Expr {
                        kind: ExprKind::StructLit { path, fields },
                        span: tok.span.merge(&brace_end),
                    })
                } else if is_path {
                    Some(Expr {
                        kind: ExprKind::Path(path),
                        span: tok.span.merge(&end),
                    })
                } else {
                    Some(Expr {
                        kind: ExprKind::Ident(first),
                        span: tok.span,
                    })
                }
            }
            TokenKind::Arena if matches!(self.peek_next_kind(), TokenKind::ColonColon) => {
                self.advance();
                let mut end = tok.span.clone();
                let mut path = vec![tok.lexeme];
                while self.match_kind(&TokenKind::ColonColon).is_some() {
                    let (seg, seg_span) = self.expect_ident("un segmento de ruta")?;
                    end = seg_span;
                    path.push(seg);
                }
                Some(Expr {
                    kind: ExprKind::Path(path),
                    span: tok.span.merge(&end),
                })
            }
            _ => {
                let got = self.current_display();
                self.emit_error(
                    "E2001",
                    tok.span,
                    format!("Se esperaba una expresión, se encontró {got}"),
                );
                None
            }
        }
    }

    fn parse_match_expr(&mut self) -> Option<Expr> {
        let start = self.advance().span; // "match"
        let scrutinee = self.parse_expr_no_struct()?;
        self.expect(&TokenKind::LBrace, "'{'")?;

        let mut arms = Vec::new();
        while !self.check(&TokenKind::RBrace) && !self.is_eof() {
            let pattern = self.parse_pattern()?;
            self.expect(&TokenKind::FatArrow, "'=>'")?;
            let (body, arm_end) = if self.check(&TokenKind::LBrace) {
                let block = self.parse_block()?;
                let end = block.span.clone();
                self.match_kind(&TokenKind::Comma);
                (MatchArmBody::Block(block), end)
            } else {
                let expr = self.parse_expr()?;
                let end = expr.span.clone();
                if self.match_kind(&TokenKind::Comma).is_none() && !self.check(&TokenKind::RBrace) {
                    self.expect(&TokenKind::Comma, "',' o '}'")?;
                }
                (MatchArmBody::Expr(expr), end)
            };
            let arm_span = pattern.span.merge(&arm_end);
            arms.push(MatchArm {
                pattern,
                body,
                span: arm_span,
            });
        }

        let end = self.expect(&TokenKind::RBrace, "'}'")?.span;
        Some(Expr {
            kind: ExprKind::Match {
                scrutinee: Box::new(scrutinee),
                arms,
            },
            span: start.merge(&end),
        })
    }

    fn parse_pattern(&mut self) -> Option<Pattern> {
        let tok = self.current().clone();
        match tok.kind {
            TokenKind::Ident(ref s) if s == "_" => {
                self.advance();
                Some(Pattern {
                    kind: PatternKind::Wildcard,
                    span: tok.span,
                })
            }
            TokenKind::True => {
                self.advance();
                Some(Pattern {
                    kind: PatternKind::BoolLit(true),
                    span: tok.span,
                })
            }
            TokenKind::False => {
                self.advance();
                Some(Pattern {
                    kind: PatternKind::BoolLit(false),
                    span: tok.span,
                })
            }
            TokenKind::IntLit(val) => {
                self.advance();
                Some(Pattern {
                    kind: PatternKind::IntLit(val),
                    span: tok.span,
                })
            }
            TokenKind::Minus => {
                self.advance();
                let next = self.current().clone();
                if let TokenKind::IntLit(val) = next.kind {
                    self.advance();
                    if let Some(neg) = val.checked_neg() {
                        Some(Pattern {
                            kind: PatternKind::IntLit(neg),
                            span: tok.span.merge(&next.span),
                        })
                    } else {
                        self.emit_error(
                            "E2001",
                            tok.span.merge(&next.span),
                            "Literal entero negativo fuera de rango en patrón",
                        );
                        None
                    }
                } else {
                    let got = self.current_display();
                    self.emit_error(
                        "E2001",
                        next.span,
                        format!(
                            "Se esperaba un literal entero tras '-' en patrón, se encontró {got}"
                        ),
                    );
                    None
                }
            }
            TokenKind::Ident(first) => {
                self.advance();
                let is_short_opt_res = matches!(first.as_str(), "Some" | "None" | "Ok" | "Err");
                if !self.check(&TokenKind::ColonColon) && !is_short_opt_res {
                    self.emit_error(
                        "E2001",
                        tok.span,
                        format!(
                            "Patrón inválido '{first}': se esperaba '_', un literal o una variante 'Enum::Variante'"
                        ),
                    );
                    return None;
                }
                let mut path = vec![first];
                let mut end = tok.span.clone();
                while self.match_kind(&TokenKind::ColonColon).is_some() {
                    let (seg, seg_span) = self.expect_ident("un nombre de variante")?;
                    end = seg_span;
                    path.push(seg);
                }

                let mut bindings = Vec::new();
                if self.match_kind(&TokenKind::LParen).is_some() {
                    while !self.check(&TokenKind::RParen) && !self.is_eof() {
                        let (b_name, b_span) = self.expect_ident("un nombre de variable o '_'")?;
                        let kind = if b_name == "_" {
                            PatternBindingKind::Wildcard
                        } else {
                            PatternBindingKind::Ident(b_name)
                        };
                        bindings.push(PatternBinding { kind, span: b_span });
                        if self.match_kind(&TokenKind::Comma).is_none() {
                            break;
                        }
                    }
                    end = self.expect(&TokenKind::RParen, "')'")?.span;
                }

                Some(Pattern {
                    kind: PatternKind::Variant { path, bindings },
                    span: tok.span.merge(&end),
                })
            }
            _ => {
                let got = self.current_display();
                self.emit_error(
                    "E2001",
                    tok.span,
                    format!("Se esperaba un patrón ('_', literal o 'Enum::Variante'), se encontró {got}"),
                );
                None
            }
        }
    }

    fn infix_binding_power(kind: &TokenKind) -> Option<(BinaryOp, u8, u8)> {
        match kind {
            // `==>` es asociativo por la derecha
            TokenKind::Implies => Some((BinaryOp::Implies, 2, 1)),
            TokenKind::OrOr => Some((BinaryOp::Or, 3, 4)),
            TokenKind::AndAnd => Some((BinaryOp::And, 5, 6)),
            TokenKind::EqEq => Some((BinaryOp::Eq, 7, 8)),
            TokenKind::BangEq => Some((BinaryOp::Ne, 7, 8)),
            TokenKind::Lt => Some((BinaryOp::Lt, 9, 10)),
            TokenKind::LtEq => Some((BinaryOp::Le, 9, 10)),
            TokenKind::Gt => Some((BinaryOp::Gt, 9, 10)),
            TokenKind::GtEq => Some((BinaryOp::Ge, 9, 10)),
            TokenKind::Plus => Some((BinaryOp::Add, 11, 12)),
            TokenKind::Minus => Some((BinaryOp::Sub, 11, 12)),
            TokenKind::Star => Some((BinaryOp::Mul, 13, 14)),
            TokenKind::Slash => Some((BinaryOp::Div, 13, 14)),
            TokenKind::Percent => Some((BinaryOp::Mod, 13, 14)),
            _ => None,
        }
    }
}
