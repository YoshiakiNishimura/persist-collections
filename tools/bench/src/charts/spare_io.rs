//! Priming a spare log file before a rotation against creating it sparse:
//! the rotating write, the tail of all writes, and throughput.
use super::{
    Chart, Entry, Outcome, ensure,
    parts::{NS_PER_S, NS_PER_US, Span, column_bar, longest, medians},
};
use crate::cast;
use crate::{
    pyfmt::grouped,
    stats::{median, sorted},
    svg::Svg,
    table::{Row, Table},
};
use std::{collections::BTreeMap, fmt::Write};

pub const ENTRY: Entry = Entry {
    name: "spare-io",
    inputs: &["measurements/prime381.csv"],
    output: "measurements/prime381.svg",
    build: |tables| build(&tables[0]),
};

/// Reads issued after each write in the three arms.
const WIDTHS: [i64; 3] = [1, 19, 99];
/// Whether the spare file is primed, with the label and bar colour.
const POLICIES: [(i64, &str, &str); 2] = [(0, "sparse", "#ac5022"), (1, "prime", "#087768")];
const ROUNDS: i64 = 12;
/// Writes per process, numbered from one.
const STEPS: i64 = 128;
/// Writes of a process that rotate the log.
const ROTATIONS: usize = 3;
/// Position of the 99% point among the 128 ordered writes of a process.
const P99_INDEX: usize = 126;
/// What one process contributes: operations per second, then microseconds
/// of the median rotating write, the 99% write, setup and drain.
type Run = [f64; 5];
const RATE: usize = 0;
/// The charted columns of a `Run` and where their bars start.
const COLUMNS: [(usize, u32); 3] = [(1, 185), (2, 435), (RATE, 690)];
/// Pixel width of the longest bar of a column.
const BAR: f64 = 160.0;
const FIRST_Y: u32 = 52;
const ROW_STEP: u32 = 49;
const BAR_HEIGHT: u32 = 24;
/// Text baselines below the top of a bar: the row label and the values.
const LABEL_BASELINE: u32 = 19;
const VALUE_BASELINE: u32 = 18;

fn run(width: i64, rows: &[Row<'_>]) -> Result<Run, String> {
    ensure(rows.iter().map(|row| row.int("step")).eq(1..=STEPS), || {
        format!("a process does not have steps 1 to {STEPS} in order")
    })?;
    let writes = || rows.iter().map(|row| row.int("write_ns") as f64);
    let rotating: Vec<f64> = rows
        .iter()
        .filter(|row| row.int("rotation") != 0)
        .map(|row| row.int("write_ns") as f64)
        .collect();
    ensure(rotating.len() == ROTATIONS, || {
        format!("a process has {} rotating writes", rotating.len())
    })?;
    let (setup, drain) = (rows[0].int("setup_ns"), rows[0].int("drain_ns"));
    let elapsed = rows.iter().fold(setup + drain, |total, row| {
        total + row.int("batch_ns") + row.int("write_ns")
    });
    Ok([
        (STEPS * (1 + width)) as f64 * NS_PER_S / elapsed as f64,
        median(rotating) / NS_PER_US,
        sorted(writes())[P99_INDEX] / NS_PER_US,
        setup as f64 / NS_PER_US,
        drain as f64 / NS_PER_US,
    ])
}

/// The chart of this experiment, from its archived table.
///
/// # Errors
///
/// When the table is not the complete run this chart draws. The message names the first difference.
pub fn build(table: &Table) -> Outcome {
    let mut processes: BTreeMap<(i64, i64, i64), Vec<Row<'_>>> = BTreeMap::new();
    for row in table.rows() {
        // Every column of this file is an integer.
        for name in &table.header {
            row.int(name);
        }
        processes
            .entry((row.int("width"), row.int("prime"), row.int("round")))
            .or_default()
            .push(row);
    }
    let expected = WIDTHS.len() * POLICIES.len() * cast::to_usize(ROUNDS);
    ensure(processes.len() == expected, || {
        format!("expected {expected} processes, found {}", processes.len())
    })?;
    let mut notes = String::new();
    let mut data: Vec<(String, Run)> = Vec::new();
    for width in WIDTHS {
        for (prime, label, _) in POLICIES {
            let runs = (1..=ROUNDS)
                .map(|round| {
                    let rows = processes
                        .get(&(width, prime, round))
                        .ok_or_else(|| format!("no process {width} / {label} / {round}"))?;
                    run(width, rows)
                })
                .collect::<Result<Vec<Run>, String>>()?;
            let name = format!("{width} / {label}");
            let rates: Vec<f64> = runs.iter().map(|run| run[RATE]).collect();
            let [_, rotating, tail, setup, drain] = medians(&runs);
            writeln!(
                notes,
                "|{name}|{}|{rotating:.1}|{tail:.1}|{setup:.1}|{drain:.1}|",
                Span::of(&rates).round(|x| grouped(x, 0)),
            )
            .expect("write to a string");
            data.push((name, medians(&runs)));
        }
    }
    let mut svg = Svg::new([
        r#"<svg xmlns="http://www.w3.org/2000/svg" width="930" height="360">"#,
        r##"<rect width="100%" height="100%" fill="#f7fafc"/>"##,
        r##"<g font-family="sans-serif" font-size="14" fill="#16344c">"##,
        r#"<text x="20" y="32">Reads / policy</text><text x="185" y="32">Rotating write µs</text><text x="435" y="32">Write p99 µs</text><text x="690" y="32">Operations/s</text>"#,
    ]);
    let mut longests = [0.0; COLUMNS.len()];
    for (slot, (column, _)) in longests.iter_mut().zip(COLUMNS) {
        *slot = longest(data.iter().map(|(_, run)| run[column]))?;
    }
    for (i, (name, run)) in data.iter().enumerate() {
        let y = FIRST_Y + cast::to_u32(i) * ROW_STEP;
        svg.push(format!(
            r#"<text x="20" y="{}">{name}</text>"#,
            y + LABEL_BASELINE
        ));
        let color = POLICIES[i % POLICIES.len()].2;
        for ((column, x), longest) in COLUMNS.into_iter().zip(longests) {
            let value = run[column];
            svg.push(column_bar(
                x,
                y,
                BAR * value / longest,
                BAR_HEIGHT,
                color,
                y + VALUE_BASELINE,
                &grouped(value, 0),
            ));
        }
    }
    Ok(Chart {
        svg: svg.finish("</g></svg>"),
        notes,
    })
}
