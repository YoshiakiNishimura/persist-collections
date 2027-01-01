//! Page cache policies across a writer rotation: what a batch of reads costs
//! in the first writes of an epoch and later, by policy.
use super::{
    Chart, Entry, Outcome, ensure,
    parts::{NS_PER_US, column_bar, longest, medians, quantile},
};
use crate::cast;
use crate::{
    stats::sum,
    svg::Svg,
    table::{Row, Table},
};
use std::fmt::Write;

pub const ENTRY: Entry = Entry {
    name: "rotation-cache",
    inputs: &["measurements/cache384.csv"],
    output: "measurements/cache384.svg",
    build: |tables| build(&tables[0]),
};

/// Reads per batch in the two arms, as written in the file.
const WIDTHS: [&str; 2] = ["19", "99"];
/// The first writes of an epoch, in which a new cache is still filling.
const EARLY_AGE: i64 = 4;
/// Epochs of a process contribute this many early rows: two epochs after
/// the first, four writes each.
const EARLY_ROWS: usize = 8;
/// Policies and their bar colours.
const POLICIES: [(&str, &str); 3] = [
    ("fresh", "#a54521"),
    ("inherit", "#3c6891"),
    ("retag", "#087768"),
];
const ROUNDS: i64 = 12;
/// What one process contributes: mean misses, pages and evictions per batch,
/// mean batch time, and the 99% and 99.9% point of single reads, in µs.
type Run = [f64; 6];
/// The charted columns of a `Run` and where their bars start.
const COLUMNS: [(usize, u32); 3] = [(0, 210), (3, 465), (4, 720)];
/// Pixel width of the longest bar of a column.
const BAR: f64 = 177.0;
const FIRST_Y: u32 = 48;
const ROW_STEP: u32 = 38;
/// Extra space after each group of policies.
const GROUP_GAP: u32 = 8;
const BAR_HEIGHT: u32 = 21;
/// The text baseline below the top of a bar.
const BASELINE: u32 = 17;

fn run(rows: &[Row<'_>]) -> Result<Run, String> {
    let mean = |column| sum(rows.iter().map(|row| row.int(column) as f64)) / rows.len() as f64;
    let points: Vec<f64> = rows
        .iter()
        .flat_map(|row| row.get("points_ns").split_whitespace())
        .map(|ns| ns.parse::<i64>().map(|ns| ns as f64))
        .collect::<Result<_, _>>()
        .map_err(|e| format!("points_ns: {e}"))?;
    Ok([
        mean("misses"),
        mean("pages"),
        mean("evictions"),
        mean("batch_ns") / NS_PER_US,
        quantile(points.iter().copied(), 99, 100)? / NS_PER_US,
        quantile(points.iter().copied(), 999, 1000)? / NS_PER_US,
    ])
}

/// The chart of this experiment, from its archived table.
///
/// # Errors
///
/// When the table is not the complete run this chart draws. The message names the first difference.
pub fn build(table: &Table) -> Outcome {
    let mut notes = String::new();
    let mut data: Vec<(String, Run)> = Vec::new();
    for width in WIDTHS {
        for early in [true, false] {
            for (policy, _) in POLICIES {
                let group: Vec<Row<'_>> = table
                    .rows()
                    .filter(|row| {
                        row.get("plan") == policy
                            && row.get("width") == width
                            && (row.int("age") <= EARLY_AGE) == early
                    })
                    .collect();
                let runs = (1..=ROUNDS)
                    .map(|round| {
                        let rows: Vec<Row<'_>> = group
                            .iter()
                            .filter(|row| row.int("round") == round)
                            .copied()
                            .collect();
                        let complete = if early {
                            rows.len() == EARLY_ROWS
                        } else {
                            !rows.is_empty()
                        };
                        ensure(complete, || {
                            format!("{width} / {policy} round {round} has {} rows", rows.len())
                        })?;
                        run(&rows)
                    })
                    .collect::<Result<Vec<Run>, String>>()?;
                let values = medians(&runs);
                let label = format!(
                    "{width} / {} / {policy}",
                    if early { "first4" } else { "later" }
                );
                let cells: Vec<String> = values.iter().map(|v| format!("{v:.2}")).collect();
                writeln!(notes, "|{label}|{}|", cells.join("|")).expect("write to a string");
                data.push((label, values));
            }
        }
    }
    let mut svg = Svg::new([
        r#"<svg xmlns="http://www.w3.org/2000/svg" width="982" height="534">"#,
        r##"<rect width="100%" height="100%" fill="#f7fafc"/>"##,
        r##"<g font-family="sans-serif" font-size="14" fill="#16344c">"##,
        r#"<text x="20" y="32">Reads / age / policy</text><text x="210" y="32">Misses / batch</text><text x="465" y="32">Batch µs</text><text x="720" y="32">Point p99 µs</text>"#,
    ]);
    let mut longests = [0.0; COLUMNS.len()];
    for (slot, (column, _)) in longests.iter_mut().zip(COLUMNS) {
        *slot = longest(data.iter().map(|(_, run)| run[column]))?;
    }
    for (i, (label, run)) in data.iter().enumerate() {
        let group = i / POLICIES.len();
        let y = FIRST_Y + cast::to_u32(i) * ROW_STEP + cast::to_u32(group) * GROUP_GAP;
        svg.push(format!(
            r#"<text x="20" y="{}">{label}</text>"#,
            y + BASELINE
        ));
        let color = POLICIES[i % POLICIES.len()].1;
        for ((column, x), longest) in COLUMNS.into_iter().zip(longests) {
            let value = run[column];
            svg.push(column_bar(
                x,
                y,
                BAR * value / longest,
                BAR_HEIGHT,
                color,
                y + BASELINE,
                &format!("{value:.2}"),
            ));
        }
    }
    Ok(Chart {
        svg: svg.finish("</g></svg>"),
        notes,
    })
}
