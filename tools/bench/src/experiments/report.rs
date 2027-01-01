//! Reading what a measured program printed.
//!
//! Measured programs report integers, one record per line. A driver checks
//! the shape of every record before it writes a row: a malformed report must
//! stop the run, not enter the archive.
use std::io;

/// An error for output that breaks the protocol between driver and child.
pub fn broken(message: impl Into<String>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message.into())
}

/// A checked condition. The message is built only when the check fails.
///
/// # Errors
///
/// With the message when `holds` is false.
pub fn ensure(holds: bool, message: impl FnOnce() -> String) -> io::Result<()> {
    if holds {
        Ok(())
    } else {
        Err(broken(message()))
    }
}

/// One integer, with surrounding blanks allowed.
///
/// # Errors
///
/// When the text is not an integer.
pub fn int(text: &str) -> io::Result<i64> {
    text.trim()
        .parse()
        .map_err(|_| broken(format!("expected an integer, found {text:?}")))
}

/// The integers of a comma-separated line.
///
/// # Errors
///
/// When a field is not an integer.
pub fn ints(line: &str) -> io::Result<Vec<i64>> {
    line.split(',').map(int).collect()
}

/// A comma-separated line that must hold exactly `N` integers.
///
/// # Errors
///
/// When a field is not an integer or the count differs.
pub fn exactly<const N: usize>(line: &str) -> io::Result<[i64; N]> {
    <[i64; N]>::try_from(ints(line)?).map_err(|found| {
        broken(format!(
            "expected {N} numbers, found {}: {line:?}",
            found.len()
        ))
    })
}

/// Integers joined by blanks: the form of a list kept in one CSV field.
pub fn spaced(values: &[i64]) -> String {
    values
        .iter()
        .map(i64::to_string)
        .collect::<Vec<_>>()
        .join(" ")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_integer_records_and_rejects_others() {
        assert_eq!(ints("3, 4,-5").unwrap(), [3, 4, -5]);
        assert!(ints("3,,5").is_err());
        assert!(ints("").is_err());
        assert_eq!(exactly::<2>("7,8").unwrap(), [7, 8]);
        assert!(exactly::<2>("7,8,9").is_err());
        assert_eq!(spaced(&[1, 20, 3]), "1 20 3");
        assert_eq!(spaced(&[]), "");
        assert!(ensure(true, || unreachable!()).is_ok());
        assert_eq!(ensure(false, || "no".into()).unwrap_err().to_string(), "no");
    }
}
