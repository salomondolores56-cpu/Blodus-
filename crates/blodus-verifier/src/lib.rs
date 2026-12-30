//! Motor de verificación formal Rattle (Cálculo WP e integración SMT Z3).

/// Identificador canónico de este crate dentro del workspace.
pub const CRATE_NAME: &str = "blodus-verifier";

#[cfg(test)]
mod tests {
    use super::CRATE_NAME;

    #[test]
    fn identifies_crate() {
        assert_eq!(CRATE_NAME, "blodus-verifier");
    }
}
