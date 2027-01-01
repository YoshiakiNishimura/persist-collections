//! Writer latency split into the write and the data sync, for the first
//! write of a process, a write that rotates the log, and every other write.
use super::{
    Chart, Entry, Outcome, ensure,
    parts::{NS_PER_US, longest, quantile},
};
use crate::cast;
use crate::{
    stats::median,
    svg::{Svg, px},
    table::{Row, Table},
};
use std::fmt::Write;

pub const ENTRY: Entry = Entry {
    name: "rotation-io",
    inputs: &["measurements/rotation380.csv"],
    output: "measurements/rotation380.svg",
    build: |tables| build(&tables[0]),
};

/// Reads issued after each write in the three arms.
const WIDTHS: [i64; 3] = [1, 19, 99];
/// Kinds of write and how many each width has: 12 rounds of 128 writes with
/// three rotations per round.
const KINDS: [(&str, usize); 3] = [("initial", 12), ("rotated", 36), ("ordinary", 1488)];
/// Pixel width of the longest stacked bar.
const BAR: f64 = 600.0;
const BAR_X: f64 = 160.0;
const FIRST_Y: u32 = 52;
const ROW_STEP: u32 = 45;
/// The text baseline below the top of a bar.
const BASELINE: u32 = 17;
/// Space between the end of the stack and its value.
const VALUE_GAP: f64 = 6.0;
/// Colours of the write part and the sync part.
const COLORS: [&str; 2] = ["#ac5022", "#087768"];

fn kind(row: &Row<'_>) -> &'static str {
    if row.get("step") == "1" {
        KINDS[0].0
    } else if row.get("rotated") == "1" {
        KINDS[1].0
    } else {
        KINDS[2].0
    }
}

/// Median and 99% point of a column, in microseconds.
fn summary(rows: &[Row<'_>], column: &str) -> Result<(f64, f64), String> {
    let micros = || rows.iter().map(|row| row.int(column) as f64 / NS_PER_US);
    Ok((median(micros()), quantile(micros(), 99, 100)?))
}

/// The chart of this experiment, from its archived table.
///
/// # Errors
///
/// When the table is not the complete run this chart draws. The message names the first difference.
pub fn build(table: &Table) -> Outcome {
    let expected = WIDTHS.len() * KINDS.iter().map(|(_, count)| count).sum::<usize>();
    ensure(table.rows.len() == expected, || {
        format!("expected {expected} writes, found {}", table.rows.len())
    })?;
    let mut notes = String::new();
    let mut data = Vec::new();
    for width in WIDTHS {
        for (label, count) in KINDS {
            let group: Vec<Row<'_>> = table
                .rows()
                .filter(|row| row.int("width") == width && kind(row) == label)
                .collect();
            ensure(group.len() == count, || {
                format!("{width} / {label} has {} writes", group.len())
            })?;
            let (write, write_tail) = summary(&group, "write_ns")?;
            let (sync, sync_tail) = summary(&group, "sync_ns")?;
            let (append, append_tail) = summary(&group, "append_ns")?;
            writeln!(
                notes,
                "|{width} / {label}|{}|{write:.1}/{write_tail:.1}|{sync:.1}/{sync_tail:.1}|{append:.1}/{append_tail:.1}|",
                group.len()
            )
            .expect("write to a string");
            data.push((format!("{width} / {label}"), [write, sync]));
        }
    }
    let scale = BAR / longest(data.iter().map(|(_, [write, sync])| write + sync))?;
    let mut svg = Svg::new([
        r#"<svg xmlns="http://www.w3.org/2000/svg" width="910" height="477">"#,
        r##"<rect width="100%" height="100%" fill="#f7fafc"/>"##,
        r##"<g font-family="sans-serif" fill="#17344f" font-size="15">"##,
        r#"<text x="20" y="30">Writer latency · median µs · write (orange) + sync_data (green)</text>"#,
    ]);
    for (i, (label, parts)) in data.iter().enumerate() {
        let y = FIRST_Y + ROW_STEP * cast::to_u32(i);
        svg.push(format!(
            r#"<text x="20" y="{}">{label}</text>"#,
            y + BASELINE
        ));
        // The first part starts at a whole pixel and prints without a
        // fraction; each later part starts where the one before ended.
        let mut x = BAR_X;
        let mut start = format!("{BAR_X:.0}");
        for (value, color) in parts.iter().zip(COLORS) {
            svg.push(format!(
                r#"<rect x="{start}" y="{y}" width="{}" height="22" fill="{color}"/>"#,
                px(value * scale)
            ));
            x += value * scale;
            start = px(x);
        }
        svg.push(format!(
            r#"<text x="{}" y="{}">{:.1} + {:.1}</text>"#,
            px(x + VALUE_GAP),
            y + BASELINE,
            parts[0],
            parts[1]
        ));
    }
    Ok(Chart {
        svg: svg.finish("</g></svg>"),
        notes,
    })
}
