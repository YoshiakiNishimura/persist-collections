//! JSON text for the small records written beside measurements.
//!
//! The archived records were written by Python's `json.dumps(value,
//! indent=2)`. This writer produces the same bytes for the values it
//! supports, so a record from a new run can be compared with an archived one
//! by `diff`. Floats are not supported: no record holds one.
use std::fmt::Write;

#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    Null,
    Int(i64),
    Text(String),
    List(Vec<Value>),
    /// Members in the order they are written.
    Object(Vec<(String, Value)>),
}

/// Spaces per nesting level in the archived records.
const INDENT: usize = 2;

/// A string literal with every non-ASCII character escaped, as `json.dumps`
/// does by default.
fn quote(text: &str, out: &mut String) {
    out.push('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            c if (' '..='\u{7f}').contains(&c) => out.push(c),
            c => {
                // Characters beyond the basic plane become a surrogate pair.
                for unit in c.encode_utf16(&mut [0; 2]) {
                    write!(out, "\\u{unit:04x}").expect("write to a string");
                }
            }
        }
    }
    out.push('"');
}

fn write(value: &Value, depth: usize, out: &mut String) {
    let pad = |depth: usize, out: &mut String| {
        out.push('\n');
        out.extend(std::iter::repeat_n(' ', depth * INDENT));
    };
    match value {
        Value::Null => out.push_str("null"),
        Value::Int(n) => write!(out, "{n}").expect("write to a string"),
        Value::Text(text) => quote(text, out),
        Value::List(items) if items.is_empty() => out.push_str("[]"),
        Value::List(items) => {
            out.push('[');
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                pad(depth + 1, out);
                write(item, depth + 1, out);
            }
            pad(depth, out);
            out.push(']');
        }
        Value::Object(members) if members.is_empty() => out.push_str("{}"),
        Value::Object(members) => {
            out.push('{');
            for (i, (name, member)) in members.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                pad(depth + 1, out);
                quote(name, out);
                out.push_str(": ");
                write(member, depth + 1, out);
            }
            pad(depth, out);
            out.push('}');
        }
    }
}

/// `json.dumps(value, indent=2)`.
pub fn dumps(value: &Value) -> String {
    let mut out = String::new();
    write(value, 0, &mut out);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn matches_python_json_dumps() {
        let value = Value::Object(vec![
            ("os".into(), Value::Text("Linux".into())),
            (
                "cpus".into(),
                Value::List(vec![Value::Int(0), Value::Int(3)]),
            ),
            (
                "lines".into(),
                Value::Object(vec![("3".into(), Value::List(vec![Value::Int(64)]))]),
            ),
            ("none".into(), Value::Null),
            ("empty".into(), Value::List(vec![])),
            ("nothing".into(), Value::Object(vec![])),
            (
                "text".into(),
                Value::Text("a\"b\\c\n\u{1}é\u{1f600}".into()),
            ),
        ]);
        // json.dumps({...}, indent=2) under CPython 3.14.
        let expected = "{\n  \"os\": \"Linux\",\n  \"cpus\": [\n    0,\n    3\n  ],\n  \"lines\": {\n    \"3\": [\n      64\n    ]\n  },\n  \"none\": null,\n  \"empty\": [],\n  \"nothing\": {},\n  \"text\": \"a\\\"b\\\\c\\n\\u0001\\u00e9\\ud83d\\ude00\"\n}";
        assert_eq!(dumps(&value), expected);
    }
}
