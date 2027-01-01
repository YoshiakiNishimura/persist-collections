//! SVG documents as lines of text.
//!
//! Charts in the archive are plain SVG written line by line. A coordinate is
//! printed with the shortest digits that round-trip, as Python prints a float,
//! so a chart rebuilt from the same CSV has the same bytes.
use crate::pyfmt::repr;
use std::{fs, io, path::Path};

/// A coordinate or length computed in floating point.
pub fn px(value: f64) -> String {
    repr(value)
}

#[derive(Clone, Debug, Default)]
pub struct Svg {
    lines: Vec<String>,
}

impl Svg {
    pub fn new<S: Into<String>>(opening: impl IntoIterator<Item = S>) -> Self {
        Self {
            lines: opening.into_iter().map(Into::into).collect(),
        }
    }

    pub fn push(&mut self, line: impl Into<String>) {
        self.lines.push(line.into());
    }

    /// Join the lines and close the document with `closing` and a newline.
    pub fn finish(mut self, closing: &str) -> String {
        self.lines.push(closing.to_owned());
        let mut text = self.lines.join("\n");
        text.push('\n');
        text
    }
}

/// The chart beside a CSV file: the same path with an `.svg` extension.
pub fn beside(csv: &Path) -> std::path::PathBuf {
    csv.with_extension("svg")
}

/// Write a finished chart to `path`.
///
/// # Errors
///
/// When the file cannot be written.
pub fn write(path: &Path, text: &str) -> io::Result<()> {
    fs::write(path, text)
}
