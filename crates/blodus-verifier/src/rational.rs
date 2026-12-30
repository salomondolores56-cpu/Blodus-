//! Aritmética exacta sobre números racionales `num / den` con detección de desbordamiento.

use std::cmp::Ordering;
use std::fmt;

/// Número racional normalizado: `den > 0` y `gcd(|num|, den) == 1`.
///
/// Todas las operaciones aritméticas son *checked*: ante desbordamiento de `i128`
/// o división por cero devuelven `None`, que el solver convierte en `Unknown`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Rational {
    num: i128,
    den: i128,
}

impl Rational {
    /// Crea un racional normalizado. Devuelve `None` si `den == 0` o si hay desbordamiento.
    pub fn new(num: i128, den: i128) -> Option<Self> {
        if den == 0 {
            return None;
        }
        if num == 0 {
            return Some(Self { num: 0, den: 1 });
        }
        let (num, den) = if den < 0 {
            (num.checked_neg()?, den.checked_neg()?)
        } else {
            (num, den)
        };
        let g = gcd_u128(num.unsigned_abs(), den.unsigned_abs());
        let g_i128 = i128::try_from(g).ok()?;
        Some(Self {
            num: num / g_i128,
            den: den / g_i128,
        })
    }

    pub fn from_int(value: i128) -> Self {
        Self { num: value, den: 1 }
    }

    pub fn zero() -> Self {
        Self { num: 0, den: 1 }
    }

    pub fn one() -> Self {
        Self { num: 1, den: 1 }
    }

    pub fn num(&self) -> i128 {
        self.num
    }

    pub fn den(&self) -> i128 {
        self.den
    }

    pub fn is_zero(&self) -> bool {
        self.num == 0
    }

    pub fn is_positive(&self) -> bool {
        self.num > 0
    }

    pub fn is_negative(&self) -> bool {
        self.num < 0
    }

    pub fn is_integer(&self) -> bool {
        self.den == 1
    }

    pub fn checked_neg(&self) -> Option<Self> {
        Some(Self {
            num: self.num.checked_neg()?,
            den: self.den,
        })
    }

    pub fn checked_add(&self, other: &Self) -> Option<Self> {
        let g = gcd_u128(self.den.unsigned_abs(), other.den.unsigned_abs());
        let g_i128 = i128::try_from(g).ok()?;
        let self_scale = other.den / g_i128;
        let other_scale = self.den / g_i128;
        let left = self.num.checked_mul(self_scale)?;
        let right = other.num.checked_mul(other_scale)?;
        let num = left.checked_add(right)?;
        let den = self.den.checked_mul(self_scale)?;
        Self::new(num, den)
    }

    pub fn checked_sub(&self, other: &Self) -> Option<Self> {
        let neg = other.checked_neg()?;
        self.checked_add(&neg)
    }

    pub fn checked_mul(&self, other: &Self) -> Option<Self> {
        let g1 =
            i128::try_from(gcd_u128(self.num.unsigned_abs(), other.den.unsigned_abs())).ok()?;
        let g2 =
            i128::try_from(gcd_u128(other.num.unsigned_abs(), self.den.unsigned_abs())).ok()?;
        let num = (self.num / g1).checked_mul(other.num / g2)?;
        let den = (self.den / g2).checked_mul(other.den / g1)?;
        Self::new(num, den)
    }

    pub fn checked_div(&self, other: &Self) -> Option<Self> {
        if other.num == 0 {
            return None;
        }
        let inv = Self::new(other.den, other.num)?;
        self.checked_mul(&inv)
    }

    /// Parte entera inferior (`⌊self⌋`).
    pub fn floor(&self) -> Option<i128> {
        let q = self.num.checked_div(self.den)?;
        let r = self.num.checked_rem(self.den)?;
        if r < 0 {
            q.checked_sub(1)
        } else {
            Some(q)
        }
    }

    /// Parte entera superior (`⌈self⌉`).
    pub fn ceil(&self) -> Option<i128> {
        let q = self.num.checked_div(self.den)?;
        let r = self.num.checked_rem(self.den)?;
        if r > 0 {
            q.checked_add(1)
        } else {
            Some(q)
        }
    }

    /// Comparación exacta sin desbordamiento silencioso.
    pub fn cmp_checked(&self, other: &Self) -> Option<Ordering> {
        let left = self.num.checked_mul(other.den)?;
        let right = other.num.checked_mul(self.den)?;
        Some(left.cmp(&right))
    }

    pub fn to_f64(&self) -> f64 {
        (self.num as f64) / (self.den as f64)
    }

    /// Parsea una cadena decimal como `"7.5"`, `"-0.1"`, `"42"` o `"1e-3"` a racional exacto.
    pub fn from_decimal_str(s: &str) -> Option<Self> {
        let s = s.trim();
        if s.is_empty() {
            return None;
        }
        let (neg, rest) = if let Some(r) = s.strip_prefix('-') {
            (true, r)
        } else if let Some(r) = s.strip_prefix('+') {
            (false, r)
        } else {
            (false, s)
        };

        let (mantissa, exp_part) = match rest.find(['e', 'E']) {
            Some(idx) => (&rest[..idx], Some(&rest[idx + 1..])),
            None => (rest, None),
        };

        let mut exp: i32 = match exp_part {
            Some(e) => e.parse::<i32>().ok()?,
            None => 0,
        };

        let (int_part, frac_part) = match mantissa.split_once('.') {
            Some((a, b)) => (a, b),
            None => (mantissa, ""),
        };

        if int_part.is_empty() && frac_part.is_empty() {
            return None;
        }
        if !int_part.bytes().all(|b| b.is_ascii_digit())
            || !frac_part.bytes().all(|b| b.is_ascii_digit())
        {
            return None;
        }

        let frac_len = i32::try_from(frac_part.len()).ok()?;
        exp = exp.checked_sub(frac_len)?;

        let mut digits = String::with_capacity(int_part.len() + frac_part.len());
        digits.push_str(int_part);
        digits.push_str(frac_part);
        let trimmed = digits.trim_start_matches('0');
        if trimmed.is_empty() {
            return Some(Self::zero());
        }

        let mut num = trimmed.parse::<i128>().ok()?;
        if neg {
            num = num.checked_neg()?;
        }

        if exp >= 0 {
            let pow = 10_i128.checked_pow(u32::try_from(exp).ok()?)?;
            Self::new(num.checked_mul(pow)?, 1)
        } else {
            let pow = 10_i128.checked_pow(u32::try_from(exp.checked_neg()?).ok()?)?;
            Self::new(num, pow)
        }
    }

    /// Convierte un literal `f64` a racional exacto mediante su representación decimal (p.ej. `0.1` -> `1/10`).
    pub fn from_f64_literal(value: f64) -> Option<Self> {
        if !value.is_finite() {
            return None;
        }
        Self::from_decimal_str(&format!("{value}"))
    }

    /// Convierte el racional a literal SMT-LIB2 (`(/ num.0 den.0)` o `num.0`).
    pub fn to_smtlib(&self) -> String {
        if self.den == 1 {
            if self.num < 0 {
                format!("(- {}.0)", self.num.unsigned_abs())
            } else {
                format!("{}.0", self.num)
            }
        } else if self.num < 0 {
            format!("(- (/ {}.0 {}.0))", self.num.unsigned_abs(), self.den)
        } else {
            format!("(/ {}.0 {}.0)", self.num, self.den)
        }
    }
}

impl fmt::Display for Rational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den == 1 {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

/// Máximo común divisor sobre `u128` (algoritmo de Euclides).
pub fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

/// Mínimo común múltiplo verificado sobre `u128`.
pub fn lcm_u128(a: u128, b: u128) -> Option<u128> {
    if a == 0 || b == 0 {
        return Some(0);
    }
    let g = gcd_u128(a, b);
    (a / g).checked_mul(b)
}
