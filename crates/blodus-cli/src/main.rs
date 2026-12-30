//! Interfaz de línea de comandos del compilador `blodusc`.

/// Devuelve el banner de versión del compilador.
fn version_banner() -> String {
    format!("blodusc {}", env!("CARGO_PKG_VERSION"))
}

fn main() {
    println!("{}", version_banner());
}

#[cfg(test)]
mod tests {
    use super::version_banner;

    #[test]
    fn formats_version_banner() {
        assert_eq!(version_banner(), "blodusc 0.1.0");
    }
}
