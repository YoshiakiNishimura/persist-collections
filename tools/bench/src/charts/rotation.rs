//! Writer rotation phases: median time per phase over all read widths.
use super::{Chart, Entry, Outcome, ensure};
use crate::cast;
use crate::{
    stats::median,
    svg::{Svg, px},
    table::Table,
};
use std::fmt::Write;

pub const ENTRY: Entry = Entry {
    name: "rotation",
    inputs: &["measurements/rotation379.csv"],
    output: "measurements/rotation379.svg",
    build: |tables| build(&tables[0]),
};

/// Reads issued after each write in the three arms of the experiment.
const WIDTHS: [i64; 3] = [1, 19, 99];
const ROUNDS: i64 = 12;
/// Rotations observed per round and width.
const PER_ROUND: usize = 3;
/// The first three columns identify the row; the rest are phase times.
const KEY_COLUMNS: usize = 3;
const NS_PER_US: f64 = 1000.0;
/// Pixel width of the longest bar.
const BAR: f64 = 610.0;

/// The chart of this experiment, from its archived table.
///
/// # Errors
///
/// When the table is not the complete run this chart draws. The message names the first difference.
pub fn build(table: &Table) -> Outcome {
    let expected = WIDTHS.len() * cast::to_usize(ROUNDS) * PER_ROUND;
    ensure(table.rows.len() == expected, || {
        format!("expected {expected} rotations, found {}", table.rows.len())
    })?;
    let phases = &table.header[KEY_COLUMNS..];
    let micros = |rows: &[crate::table::Row<'_>], phase: &str| {
        median(rows.iter().map(|r| r.int(phase) as f64)) / NS_PER_US
    };
    let mut notes = String::new();
    for width in WIDTHS {
        let group: Vec<_> = table.rows().filter(|r| r.int("width") == width).collect();
        for round in 1..=ROUNDS {
            let seen = group.iter().filter(|r| r.int("round") == round).count();
            ensure(seen == PER_ROUND, || {
                format!("width {width} round {round} has {seen} rotations")
            })?;
        }
        let cells: Vec<String> = phases
            .iter()
            .map(|p| format!("{:.1}", micros(&group, p)))
            .collect();
        writeln!(notes, "|{width}|{}|", cells.join("|")).expect("write to a string");
    }
    let all: Vec<_> = table.rows().collect();
    let values: Vec<f64> = phases.iter().map(|p| micros(&all, p)).collect();
    let longest = values.iter().copied().fold(f64::MIN, f64::max);
    let mut svg = Svg::new([
        r#"<svg xmlns="http://www.w3.org/2000/svg" width="880" height="340">"#,
        r##"<rect width="100%" height="100%" fill="#f7fafc"/>"##,
        r##"<g font-family="sans-serif" fill="#17344f" font-size="15">"##,
        r#"<text x="20" y="30">Writer rotation phases · median µs · 108 rotations, all read widths</text>"#,
    ]);
    for (i, (phase, value)) in phases.iter().zip(&values).enumerate() {
        let y = 50 + 39 * i;
        let width = BAR * value / longest;
        let label = phase.strip_suffix("_ns").unwrap_or(phase);
        svg.push(format!(
            r##"<text x="20" y="{}">{label}</text><rect x="130" y="{y}" width="{width:.2}" height="21" fill="#087768"/><text x="{}" y="{}">{value:.1}</text>"##,
            y + 17,
            px(140.0 + width),
            y + 17,
        ));
    }
    Ok(Chart {
        svg: svg.finish("</g></svg>"),
        notes,
    })
}
