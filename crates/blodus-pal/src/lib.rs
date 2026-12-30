//! Capa de Abstracción de Sistema Operativo (Windows, Linux y macOS).

/// Identificador canónico de este crate dentro del workspace.
pub const CRATE_NAME: &str = "blodus-pal";

#[cfg(test)]
mod tests {
    use super::CRATE_NAME;

    #[test]
    fn identifies_crate() {
        assert_eq!(CRATE_NAME, "blodus-pal");
    }
}
