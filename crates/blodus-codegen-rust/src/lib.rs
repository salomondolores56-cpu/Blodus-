//! Backend MVP de Blodus (transpilador Blodus -> Rust).

/// Identificador canónico de este crate dentro del workspace.
pub const CRATE_NAME: &str = "blodus-codegen-rust";

#[cfg(test)]
mod tests {
    use super::CRATE_NAME;

    #[test]
    fn identifies_crate() {
        assert_eq!(CRATE_NAME, "blodus-codegen-rust");
    }
}
