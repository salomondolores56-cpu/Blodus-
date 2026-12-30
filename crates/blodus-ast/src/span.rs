//! Ubicaciones de código fuente (`Span`) compartidas por todo el compilador.

/// Representa un rango de bytes y su posición inicial (1-based) dentro de un archivo fuente.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Span {
    pub file: String,
    pub start: usize,
    pub end: usize,
    pub line: usize,
    pub col: usize,
}

impl Span {
    /// Crea un nuevo `Span` con posición exacta.
    pub fn new(file: impl Into<String>, start: usize, end: usize, line: usize, col: usize) -> Self {
        Self {
            file: file.into(),
            start,
            end,
            line,
            col,
        }
    }

    /// Crea un `Span` sintético en la línea 1, columna 1.
    pub fn synthetic(file: impl Into<String>) -> Self {
        Self {
            file: file.into(),
            start: 0,
            end: 0,
            line: 1,
            col: 1,
        }
    }

    /// Combina dos spans en el span mínimo que cubre ambos.
    pub fn merge(&self, other: &Span) -> Span {
        let (line, col, start) = if self.start <= other.start {
            (self.line, self.col, self.start)
        } else {
            (other.line, other.col, other.start)
        };
        let end = self.end.max(other.end);
        Span {
            file: self.file.clone(),
            start,
            end,
            line,
            col,
        }
    }
}
