//! Grafo de Memoria Semántica (BLAKE3 y Context Slicing) de Blodus.

/// Identificador canónico de este crate dentro del workspace.
pub const CRATE_NAME: &str = "blodus-smg";

#[cfg(test)]
mod tests {
    use super::CRATE_NAME;

    #[test]
    fn identifies_crate() {
        assert_eq!(CRATE_NAME, "blodus-smg");
    }
}
