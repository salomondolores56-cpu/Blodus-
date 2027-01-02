//! Tokenizador determinista de Blodus.

pub mod lexer;
pub mod token;

pub use lexer::{tokenize, LexResult, Lexer};
pub use token::{Token, TokenKind};

/// Identificador canónico de este crate dentro del workspace.
pub const CRATE_NAME: &str = "blodus-lexer";

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn identifies_crate() {
        assert_eq!(CRATE_NAME, "blodus-lexer");
    }

    #[test]
    fn distinguishes_implies_fat_arrow_eq_and_assign() {
        let res = tokenize("ops.bld", "==> => == =");
        assert!(res.is_ok());
        let kinds: Vec<_> = res.tokens.iter().map(|t| &t.kind).collect();
        assert_eq!(
            kinds,
            vec![
                &TokenKind::Implies,
                &TokenKind::FatArrow,
                &TokenKind::EqEq,
                &TokenKind::Eq,
                &TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn scans_keywords_and_contextual_query_identifier() {
        let src = "fn component system hot_module uses none requires ensures invariant decreases read write parallel for in forall exists query self result";
        let res = tokenize("kw.bld", src);
        assert!(res.is_ok());
        let kinds: Vec<_> = res.tokens.iter().map(|t| &t.kind).collect();
        assert_eq!(
            kinds,
            vec![
                &TokenKind::Fn,
                &TokenKind::Component,
                &TokenKind::System,
                &TokenKind::HotModule,
                &TokenKind::Uses,
                &TokenKind::None,
                &TokenKind::Requires,
                &TokenKind::Ensures,
                &TokenKind::Invariant,
                &TokenKind::Decreases,
                &TokenKind::Read,
                &TokenKind::Write,
                &TokenKind::Parallel,
                &TokenKind::For,
                &TokenKind::In,
                &TokenKind::ForAll,
                &TokenKind::Exists,
                &TokenKind::Ident("query".to_string()),
                &TokenKind::Ident("self".to_string()),
                &TokenKind::Ident("result".to_string()),
                &TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn scans_numbers_and_field_access_without_confusion() {
        let res = tokenize("num.bld", "42 7.5 10000 0.0 u.x");
        assert!(res.is_ok());
        let kinds: Vec<_> = res.tokens.iter().map(|t| &t.kind).collect();
        assert_eq!(
            kinds,
            vec![
                &TokenKind::IntLit(42),
                &TokenKind::FloatLit(7.5),
                &TokenKind::IntLit(10000),
                &TokenKind::FloatLit(0.0),
                &TokenKind::Ident("u".to_string()),
                &TokenKind::Dot,
                &TokenKind::Ident("x".to_string()),
                &TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn tracks_spans_across_crlf_and_comments() {
        let src = "// line 1\r\n/* block\n   comment */ let x = 1;";
        let res = tokenize("win.bld", src);
        assert!(res.is_ok());
        let let_tok = &res.tokens[0];
        assert_eq!(let_tok.kind, TokenKind::Let);
        assert_eq!(let_tok.span.line, 3);
        assert_eq!(let_tok.span.col, 15);
    }

    #[test]
    fn reports_unexpected_char_and_unterminated_literals() {
        let bad_char = tokenize("bad.bld", "let @ = 1;");
        assert!(!bad_char.is_ok());
        assert_eq!(bad_char.diagnostics[0].code, "E1001");

        let bad_str = tokenize("str.bld", "let s = \"unterminated");
        assert!(!bad_str.is_ok());
        assert_eq!(bad_str.diagnostics[0].code, "E1002");

        let bad_comment = tokenize("cmt.bld", "/* never closed");
        assert!(!bad_comment.is_ok());
        assert_eq!(bad_comment.diagnostics[0].code, "E1003");
    }

    #[test]
    fn scans_while_and_dot_dot_ranges_without_float_confusion() {
        let res = tokenize("range.bld", "while i < 10 { for k in 0..10 { a[k] } }");
        assert!(res.is_ok(), "diagnósticos: {:?}", res.diagnostics);
        let kinds: Vec<_> = res.tokens.iter().map(|t| &t.kind).collect();
        assert_eq!(
            kinds,
            vec![
                &TokenKind::While,
                &TokenKind::Ident("i".to_string()),
                &TokenKind::Lt,
                &TokenKind::IntLit(10),
                &TokenKind::LBrace,
                &TokenKind::For,
                &TokenKind::Ident("k".to_string()),
                &TokenKind::In,
                &TokenKind::IntLit(0),
                &TokenKind::DotDot,
                &TokenKind::IntLit(10),
                &TokenKind::LBrace,
                &TokenKind::Ident("a".to_string()),
                &TokenKind::LBracket,
                &TokenKind::Ident("k".to_string()),
                &TokenKind::RBracket,
                &TokenKind::RBrace,
                &TokenKind::RBrace,
                &TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn scans_import_keyword_and_string_escapes_including_nul() {
        let res = tokenize(
            "imp.bld",
            r#"import "std/io.bld"; let s = "a\0b\nc\t\"\\";"#,
        );
        assert!(res.is_ok(), "diagnósticos: {:?}", res.diagnostics);
        assert_eq!(res.tokens[0].kind, TokenKind::Import);
        assert_eq!(
            res.tokens[1].kind,
            TokenKind::StringLit("std/io.bld".to_string())
        );
        assert_eq!(
            res.tokens[6].kind,
            TokenKind::StringLit("a\0b\nc\t\"\\".to_string())
        );
    }

    #[test]
    fn scans_enum_match_and_wildcard_underscore() {
        let res = tokenize("match_enum.bld", "enum Event { Ping } match ev { _ => 0 }");
        assert!(res.is_ok(), "diagnósticos: {:?}", res.diagnostics);
        let kinds: Vec<_> = res.tokens.iter().map(|t| &t.kind).collect();
        assert_eq!(
            kinds,
            vec![
                &TokenKind::Enum,
                &TokenKind::Ident("Event".to_string()),
                &TokenKind::LBrace,
                &TokenKind::Ident("Ping".to_string()),
                &TokenKind::RBrace,
                &TokenKind::Match,
                &TokenKind::Ident("ev".to_string()),
                &TokenKind::LBrace,
                &TokenKind::Ident("_".to_string()),
                &TokenKind::FatArrow,
                &TokenKind::IntLit(0),
                &TokenKind::RBrace,
                &TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn scans_arena_keyword_distinct_from_arena_type_ident() {
        let res = tokenize(
            "arena.bld",
            "fn f(a: Arena) uses(alloc) { arena b(1024) {} }",
        );
        assert!(res.is_ok(), "diagnósticos: {:?}", res.diagnostics);
        let kinds: Vec<_> = res.tokens.iter().map(|t| &t.kind).collect();
        assert_eq!(
            kinds,
            vec![
                &TokenKind::Fn,
                &TokenKind::Ident("f".to_string()),
                &TokenKind::LParen,
                &TokenKind::Ident("a".to_string()),
                &TokenKind::Colon,
                &TokenKind::Ident("Arena".to_string()),
                &TokenKind::RParen,
                &TokenKind::Uses,
                &TokenKind::LParen,
                &TokenKind::Ident("alloc".to_string()),
                &TokenKind::RParen,
                &TokenKind::LBrace,
                &TokenKind::Arena,
                &TokenKind::Ident("b".to_string()),
                &TokenKind::LParen,
                &TokenKind::IntLit(1024),
                &TokenKind::RParen,
                &TokenKind::LBrace,
                &TokenKind::RBrace,
                &TokenKind::RBrace,
                &TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn scans_question_mark_and_option_result_idents_without_breaking_none_keyword() {
        let res = tokenize(
            "opt_res.bld",
            "uses(none) Option<Result<i64, str>> Some(x)? None Ok(1) Err(e)",
        );
        assert!(res.is_ok(), "diagnósticos: {:?}", res.diagnostics);
        let kinds: Vec<_> = res.tokens.iter().map(|t| &t.kind).collect();
        assert_eq!(
            kinds,
            vec![
                &TokenKind::Uses,
                &TokenKind::LParen,
                &TokenKind::None,
                &TokenKind::RParen,
                &TokenKind::Ident("Option".to_string()),
                &TokenKind::Lt,
                &TokenKind::Ident("Result".to_string()),
                &TokenKind::Lt,
                &TokenKind::Ident("i64".to_string()),
                &TokenKind::Comma,
                &TokenKind::Ident("str".to_string()),
                &TokenKind::Gt,
                &TokenKind::Gt,
                &TokenKind::Ident("Some".to_string()),
                &TokenKind::LParen,
                &TokenKind::Ident("x".to_string()),
                &TokenKind::RParen,
                &TokenKind::Question,
                &TokenKind::Ident("None".to_string()),
                &TokenKind::Ident("Ok".to_string()),
                &TokenKind::LParen,
                &TokenKind::IntLit(1),
                &TokenKind::RParen,
                &TokenKind::Ident("Err".to_string()),
                &TokenKind::LParen,
                &TokenKind::Ident("e".to_string()),
                &TokenKind::RParen,
                &TokenKind::Eof,
            ]
        );
    }
}
