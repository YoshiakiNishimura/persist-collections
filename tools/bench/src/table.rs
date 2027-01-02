//! Measurement tables: the CSV form every experiment writes and every chart reads.
//!
//! A table is a header and rows of text fields. Reading follows Python's
//! `csv.DictReader` and writing follows `csv.writer(lineterminator="\n")`, so
//! archived files parse the same way and new files have the same bytes.
use std::{
    fs,
    io::{self, Write},
    path::Path,
};

#[derive(Clone, Debug, PartialEq)]
pub struct Table {
    pub header: Vec<String>,
    pub rows: Vec<Vec<String>>,
}

/// One row with its header, for access by column name.
#[derive(Clone, Copy)]
pub struct Row<'a> {
    header: &'a [String],
    fields: &'a [String],
}

impl<'a> Row<'a> {
    /// The text of a column, like `row["name"]`.
    ///
    /// # Panics
    ///
    /// On a name the header lacks.
    pub fn get(&self, column: &str) -> &'a str {
        let index = self
            .header
            .iter()
            .position(|name| name == column)
            .unwrap_or_else(|| panic!("no column {column:?}"));
        &self.fields[index]
    }

    /// `int(row[column])`.
    ///
    /// # Panics
    ///
    /// On a name the header lacks, and on text that is not an integer.
    pub fn int(&self, column: &str) -> i64 {
        let text = self.get(column);
        text.trim()
            .parse()
            .unwrap_or_else(|_| panic!("column {column:?} holds {text:?}, not an integer"))
    }

    /// `float(row[column])`.
    ///
    /// # Panics
    ///
    /// On a name the header lacks, and on text that is not a number.
    pub fn float(&self, column: &str) -> f64 {
        let text = self.get(column);
        text.trim()
            .parse()
            .unwrap_or_else(|_| panic!("column {column:?} holds {text:?}, not a number"))
    }

    pub fn fields(&self) -> &'a [String] {
        self.fields
    }
}

impl Table {
    /// Whether the header names `column`.
    #[must_use]
    pub fn has(&self, column: &str) -> bool {
        self.header.iter().any(|name| name == column)
    }

    pub fn rows(&self) -> impl ExactSizeIterator<Item = Row<'_>> + Clone {
        self.rows.iter().map(|fields| Row {
            header: &self.header,
            fields,
        })
    }

    pub fn parse(text: &str) -> Self {
        let mut records = records(text).into_iter();
        let header = records.next().unwrap_or_default();
        // DictReader skips rows without any field.
        let rows = records.filter(|row| !row.is_empty()).collect();
        Self { header, rows }
    }

    /// The table in the CSV file at `path`.
    ///
    /// # Errors
    ///
    /// When the file cannot be read as text.
    pub fn read(path: impl AsRef<Path>) -> io::Result<Self> {
        Ok(Self::parse(&fs::read_to_string(path)?))
    }
}

/// Split CSV text into records. A blank line gives an empty record.
pub fn records(text: &str) -> Vec<Vec<String>> {
    let mut out = Vec::new();
    let mut row = Vec::new();
    let mut field = String::new();
    let (mut quoted, mut any) = (false, false);
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        if quoted {
            match c {
                '"' if chars.peek() == Some(&'"') => {
                    chars.next();
                    field.push('"');
                }
                '"' => quoted = false,
                c => field.push(c),
            }
            continue;
        }
        match c {
            '"' if field.is_empty() => {
                quoted = true;
                any = true;
            }
            ',' => {
                row.push(std::mem::take(&mut field));
                any = true;
            }
            '\r' | '\n' => {
                if c == '\r' && chars.peek() == Some(&'\n') {
                    chars.next();
                }
                if any || !field.is_empty() {
                    row.push(std::mem::take(&mut field));
                }
                out.push(std::mem::take(&mut row));
                any = false;
            }
            c => field.push(c),
        }
    }
    if any || !field.is_empty() {
        row.push(field);
        out.push(row);
    }
    out
}

/// Quote a field only when it needs it, as `csv.QUOTE_MINIMAL` does.
fn quote(field: &str, alone: bool) -> String {
    if field.contains([',', '"', '\r', '\n']) || (alone && field.is_empty()) {
        return format!("\"{}\"", field.replace('"', "\"\""));
    }
    field.to_owned()
}

/// One CSV line with a trailing newline.
pub fn line<S: AsRef<str>>(fields: &[S]) -> String {
    let alone = fields.len() == 1;
    let mut out = fields
        .iter()
        .map(|field| quote(field.as_ref(), alone))
        .collect::<Vec<_>>()
        .join(",");
    out.push('\n');
    out
}

/// A CSV sink that hands each row to the writer at once, so a run that stops
/// early keeps the rows already measured.
pub struct Sink<W: Write> {
    out: W,
}

impl<W: Write> Sink<W> {
    /// A sink that starts with the comma-separated `header`.
    ///
    /// # Errors
    ///
    /// When the header cannot be written.
    pub fn new(mut out: W, header: &str) -> io::Result<Self> {
        out.write_all(line(&header.split(',').collect::<Vec<_>>()).as_bytes())?;
        Ok(Self { out })
    }

    /// Write one row.
    ///
    /// # Errors
    ///
    /// When the row cannot be written.
    pub fn row<S: AsRef<str>>(&mut self, fields: &[S]) -> io::Result<()> {
        self.out.write_all(line(fields).as_bytes())
    }

    /// Flush the writer.
    ///
    /// # Errors
    ///
    /// When the writer cannot be flushed.
    pub fn flush(&mut self) -> io::Result<()> {
        self.out.flush()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_and_writes_like_the_python_csv_module() {
        let text = "a,b,c\n1,\"x,y\",\"say \"\"hi\"\"\"\n\n2,,\n\"multi\nline\",3,4\r\n";
        let table = Table::parse(text);
        assert_eq!(table.header, ["a", "b", "c"]);
        assert_eq!(
            table.rows,
            [
                vec!["1", "x,y", "say \"hi\""],
                vec!["2", "", ""],
                vec!["multi\nline", "3", "4"],
            ]
        );
        let row = table.rows().next().unwrap();
        assert_eq!((row.int("a"), row.get("b")), (1, "x,y"));
        assert_eq!(
            line(&["1", "x,y", "say \"hi\"", ""]),
            "1,\"x,y\",\"say \"\"hi\"\"\",\n"
        );
        assert_eq!(line(&[""]), "\"\"\n");
        let mut out = Vec::new();
        let mut sink = Sink::new(&mut out, "k,v").unwrap();
        sink.row(&["1".to_owned(), "two".to_owned()]).unwrap();
        assert_eq!(out, b"k,v\n1,two\n");
    }
}
