//! Checks on what a measured program printed. A driver refuses to record a
//! run whose output has an unexpected shape: a row built from a misread line
//! would look like a measurement.
use std::io;

/// Fail with `message` unless `holds`.
///
/// # Errors
///
/// With `message` when `holds` is false.
pub fn require(holds: bool, message: impl FnOnce() -> String) -> io::Result<()> {
    if holds {
        Ok(())
    } else {
        Err(io::Error::other(message()))
    }
}

/// One integer as a measured program prints it. Wide enough for a sum of
/// nanosecond counters.
///
/// # Errors
///
/// When the text is not an integer.
pub fn int(text: &str) -> io::Result<i128> {
    text.trim()
        .parse()
        .map_err(|_| io::Error::other(format!("expected an integer, got {text:?}")))
}

/// The integers of one comma-separated line.
///
/// # Errors
///
/// When a field is not an integer.
pub fn ints(line: &str) -> io::Result<Vec<i128>> {
    line.split(',').map(int).collect()
}

/// The fields of one comma-separated line, kept as printed.
pub fn split(line: &str) -> Vec<String> {
    line.split(',').map(str::to_owned).collect()
}

/// Remove and return line `index`, as the drivers peel optional lines off a
/// report in a fixed order.
///
/// # Errors
///
/// When the report has no line `index`.
pub fn take(lines: &mut Vec<String>, index: usize) -> io::Result<String> {
    require(index < lines.len(), || {
        format!(
            "output has {} line(s), expected one at {index}: {lines:?}",
            lines.len()
        )
    })?;
    Ok(lines.remove(index))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_and_peels_lines() {
        assert_eq!(ints("1,-2, 30").unwrap(), [1, -2, 30]);
        assert!(ints("1,,2").is_err());
        assert_eq!(split("a,,b"), ["a", "", "b"]);
        let mut lines = vec!["x".to_owned(), "y".to_owned()];
        assert_eq!(take(&mut lines, 1).unwrap(), "y");
        assert!(take(&mut lines, 1).is_err());
        assert!(require(false, || "no".into()).is_err());
    }
}
