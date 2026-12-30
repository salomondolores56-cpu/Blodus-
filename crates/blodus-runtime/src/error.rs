//! Error types returned by `blodus-runtime`.

use std::fmt;

use blodus_pal::PalError;

/// Errors produced by runtime storage, snapshot mapping, and hot-patching operations.
#[derive(Debug)]
pub enum RuntimeError {
    /// Error propagated from `blodus-pal`.
    Pal(PalError),
    /// Snapshot header, directory, or payload violated the expected binary format.
    InvalidSnapshot(String),
    /// Relative offset or byte range exceeded the mapped snapshot bounds.
    OutOfBounds(String),
    /// Requested snapshot column does not exist.
    ColumnNotFound(String),
    /// Integer arithmetic overflowed while computing sizes or offsets.
    Overflow(String),
    /// Resolved dynamic symbol address was null.
    NullSymbol(String),
}

impl fmt::Display for RuntimeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Pal(err) => write!(f, "PAL error: {err}"),
            Self::InvalidSnapshot(msg) => write!(f, "invalid snapshot: {msg}"),
            Self::OutOfBounds(msg) => write!(f, "out of bounds: {msg}"),
            Self::ColumnNotFound(name) => write!(f, "column not found: {name}"),
            Self::Overflow(msg) => write!(f, "arithmetic overflow: {msg}"),
            Self::NullSymbol(sym) => write!(f, "resolved symbol is null: {sym}"),
        }
    }
}

impl std::error::Error for RuntimeError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Pal(err) => Some(err),
            _ => None,
        }
    }
}

impl From<PalError> for RuntimeError {
    fn from(err: PalError) -> Self {
        Self::Pal(err)
    }
}
