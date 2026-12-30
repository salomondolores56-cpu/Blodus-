//! Runtime de Blodus: ECS SoA, arranque Zero-Load mmap y Hot-Patching RCU.

/// Identificador canónico de este crate dentro del workspace.
pub const CRATE_NAME: &str = "blodus-runtime";

#[cfg(test)]
mod tests {
    use super::CRATE_NAME;

    #[test]
    fn identifies_crate() {
        assert_eq!(CRATE_NAME, "blodus-runtime");
    }
}
