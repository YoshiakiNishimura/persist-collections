//! Number formatting that matches the archived tables and charts.
//!
//! The archive was written by Python format specifications. Rust rounds a
//! fixed precision the same way, so `{:.2}` needs no helper. The functions
//! here cover the forms that differ: `str(float)`, `:g`, `:,` and a number
//! that may be an integer or a float.
use crate::cast;
use std::fmt;

/// Shortest decimal digits of a finite `x` and its decimal exponent.
fn digits(x: f64) -> (bool, String, i32) {
    let text = format!("{:e}", x.abs());
    let (mantissa, exponent) = text.split_once('e').expect("LowerExp has an exponent");
    (
        x.is_sign_negative(),
        mantissa.replace('.', ""),
        exponent.parse().expect("decimal exponent"),
    )
}

fn scientific(digits: &str, exponent: i32) -> String {
    let (head, tail) = digits.split_at(1);
    let point = if tail.is_empty() { "" } else { "." };
    let sign = if exponent < 0 { '-' } else { '+' };
    format!("{head}{point}{tail}e{sign}{:02}", exponent.abs())
}

fn positional(digits: &str, exponent: i32) -> String {
    if exponent < 0 {
        return format!("0.{}{digits}", "0".repeat(cast::to_usize(-exponent - 1)));
    }
    let whole = cast::to_usize(exponent) + 1;
    if digits.len() <= whole {
        return format!("{digits}{}", "0".repeat(whole - digits.len()));
    }
    format!("{}.{}", &digits[..whole], &digits[whole..])
}

/// `str(x)` and `repr(x)` of a Python float.
pub fn repr(x: f64) -> String {
    if x.is_nan() {
        return "nan".into();
    }
    if x.is_infinite() {
        return if x < 0.0 { "-inf" } else { "inf" }.into();
    }
    let (negative, digits, exponent) = digits(x);
    // CPython switches to an exponent outside 1e-4 <= |x| < 1e16.
    let mut body = if (-4..16).contains(&exponent) {
        positional(&digits, exponent)
    } else {
        scientific(&digits, exponent)
    };
    if !body.contains(['.', 'e']) {
        body.push_str(".0");
    }
    if negative { format!("-{body}") } else { body }
}

/// `f"{x:g}"`: six significant digits without trailing zeros.
///
/// # Panics
///
/// When `x` is infinite or not a number.
pub fn general(x: f64) -> String {
    if x == 0.0 {
        return if x.is_sign_negative() { "-0" } else { "0" }.into();
    }
    let rounded: f64 = format!("{x:.5e}").parse().expect("round trip");
    let (negative, digits, exponent) = digits(rounded);
    let digits = digits.trim_end_matches('0');
    let digits = if digits.is_empty() { "0" } else { digits };
    let body = if (-4..6).contains(&exponent) {
        positional(digits, exponent)
    } else {
        scientific(digits, exponent)
    };
    if negative { format!("-{body}") } else { body }
}

/// Insert thousands separators into the integer part of a decimal string.
fn group(text: &str) -> String {
    let (sign, rest) = match text.strip_prefix('-') {
        Some(rest) => ("-", rest),
        None => ("", text),
    };
    let (whole, fraction) = match rest.split_once('.') {
        Some((whole, fraction)) => (whole, Some(fraction)),
        None => (rest, None),
    };
    let mut out = String::from(sign);
    for (i, c) in whole.chars().enumerate() {
        if i > 0 && (whole.len() - i) % 3 == 0 {
            out.push(',');
        }
        out.push(c);
    }
    if let Some(fraction) = fraction {
        out.push('.');
        out.push_str(fraction);
    }
    out
}

/// `f"{x:,.{places}f}"`.
pub fn grouped(x: f64, places: usize) -> String {
    group(&format!("{x:.places$}"))
}

/// `f"{n:,}"` for an integer.
pub fn grouped_int(n: i64) -> String {
    group(&n.to_string())
}

/// A Python number: arithmetic on integers stays exact until a division or a
/// float joins in, and the two kinds print differently.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Num {
    Int(i64),
    Float(f64),
}

impl Num {
    #[expect(
        clippy::cast_precision_loss,
        reason = "a Python int formats as the float of the same value"
    )]
    pub fn f64(self) -> f64 {
        match self {
            Num::Int(n) => n as f64,
            Num::Float(x) => x,
        }
    }

    /// `f"{value:g}"`.
    pub fn general(self) -> String {
        general(self.f64())
    }
}

impl fmt::Display for Num {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Num::Int(n) => write!(f, "{n}"),
            Num::Float(x) => f.write_str(&repr(*x)),
        }
    }
}

/// `html.escape(text)`.
pub fn escape(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for c in text.chars() {
        match c {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#x27;"),
            c => out.push(c),
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    // Each expected string is what CPython 3.14 prints for the same value.
    #[test]
    fn matches_python() {
        for (x, text) in [
            (0.1 + 0.2, "0.30000000000000004"),
            (5.0, "5.0"),
            (-0.0, "-0.0"),
            (1e16, "1e+16"),
            (123_456_789_012_345_680.0, "1.2345678901234568e+17"),
            (9_999_999_999_999_998.0, "9999999999999998.0"),
            (0.0001, "0.0001"),
            (0.000_012_34, "1.234e-05"),
            (610.0 * 3.7 / 9.1, "248.02197802197804"),
            (1.5e300, "1.5e+300"),
            (f64::INFINITY, "inf"),
        ] {
            assert_eq!(repr(x), text);
        }
        for (x, text) in [
            (0.0, "0"),
            (3.0, "3"),
            (2.5, "2.5"),
            (1_234_567.0, "1.23457e+06"),
            (123_456.0, "123456"),
            (0.000_123_4, "0.0001234"),
            (0.000_012_34, "1.234e-05"),
            (999_999.5, "1e+06"),
            (-12.340, "-12.34"),
        ] {
            assert_eq!(general(x), text);
        }
        assert_eq!(grouped(1_234_567.891, 0), "1,234,568");
        assert_eq!(grouped(-1234.5, 2), "-1,234.50");
        assert_eq!(grouped(999.4, 0), "999");
        assert_eq!(grouped_int(1000), "1,000");
        assert_eq!(grouped_int(-123_456), "-123,456");
        assert_eq!(format!("{:+.1}", 0.04), "+0.0");
        assert_eq!(format!("{:.1}", 0.25), "0.2");
        assert_eq!(format!("{:.1}", 0.35), "0.3");
        assert_eq!(Num::Int(7).to_string(), "7");
        assert_eq!(Num::Float(7.0).to_string(), "7.0");
        assert_eq!(escape("a<b & 'c'"), "a&lt;b &amp; &#x27;c&#x27;");
    }
}
