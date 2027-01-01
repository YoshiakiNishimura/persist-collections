//! Page prefault policies after a writer rotation: latency quantiles of each
//! process, then medians over processes. Runs are never pooled.
use super::{
    Chart, Entry, Outcome, ensure,
    parts::{BarRow, NS_PER_S, NS_PER_US, Span, longest, medians, quantile},
};
use crate::cast;
use crate::{
    pyfmt::{general, grouped},
    stats::median,
    svg::Svg,
    table::{Row, Table},
};
use std::{collections::BTreeMap, fmt::Write};

pub const ENTRY: Entry = Entry {
    name: "prefault",
    inputs: &["measurements/prefault388.csv"],
    output: "measurements/prefault388.svg",
    build: |tables| build(&tables[0]),
};

/// Writes per process; each is followed by a batch of point reads.
const STEPS: usize = 128;
/// Point reads issued after each write in the two arms.
const WIDTHS: [i64; 2] = [19, 99];
/// Policies and their bar colours. The first is the baseline of the others.
const POLICIES: [(&str, &str); 3] = [
    ("lazy", "#687895"),
    ("inline", "#128473"),
    ("worker", "#3367ac"),
];
/// Processes per width and policy.
const ROUNDS: i64 = 24;
/// Rotations a process observes after its first epoch.
const ROTATIONS: usize = 3;
/// The reads that follow a rotation closely: this many writes of an epoch.
const EARLY_AGE: i64 = 4;
/// Ranks of the reported quantiles, in thousandths.
const P99: usize = 990;
const P999: usize = 999;
const PER_MILLE: usize = 1000;
/// Pixel width of the longest bar.
const BAR: f64 = 470.0;
const ROW: BarRow = BarRow {
    label_x: 16,
    bar_x: 145,
    value_x: 155,
    rise: 15,
    height: 18,
};
const FIRST_Y: u32 = 60;
const ROW_STEP: u32 = 36;
/// Extra space between the two widths.
const GROUP_GAP: u32 = 10;

/// What one process contributes, in the order of the note's columns.
const RATE: usize = 0;
const POINT_P99: usize = 3;
type Run = [f64; 8];

type Key<'a> = (i64, &'a str, i64);

fn key<'a>(row: &Row<'a>) -> Key<'a> {
    (row.int("width"), row.get("policy"), row.int("round"))
}

fn micros(ns: &[f64], rank: usize) -> Result<f64, String> {
    Ok(quantile(ns.iter().copied(), rank, PER_MILLE)? / NS_PER_US)
}

/// Reduce the rows of one process.
fn run(width: i64, rows: &[Row<'_>]) -> Result<Run, String> {
    let first = rows[0];
    let int = |row: &Row<'_>, column| row.int(column) as f64;
    let writes: Vec<f64> = rows.iter().map(|row| int(row, "write_ns")).collect();
    let batches: Vec<Vec<f64>> = rows
        .iter()
        .map(|row| {
            row.get("points_ns")
                .split_whitespace()
                .map(|ns| ns.parse::<i64>().map(|ns| ns as f64))
                .collect::<Result<_, _>>()
                .map_err(|e| format!("points_ns: {e}"))
        })
        .collect::<Result<_, _>>()?;
    let elapsed = rows.iter().fold(
        first.int("setup_ns") + first.int("drain_ns"),
        |total, row| total + row.int("write_ns") + row.int("batch_ns"),
    );
    let rotations: Vec<f64> = rows
        .iter()
        .filter(|row| row.int("epoch") != 0 && row.int("age") == 1)
        .map(|row| int(row, "write_ns"))
        .collect();
    ensure(rotations.len() == ROTATIONS, || {
        format!("a process has {} rotations", rotations.len())
    })?;
    let points: Vec<f64> = batches.iter().flatten().copied().collect();
    // The first read of a batch is left out: it pays for the write before it.
    let early: Vec<f64> = rows
        .iter()
        .zip(&batches)
        .filter(|(row, _)| row.int("epoch") >= 2 && row.int("age") <= EARLY_AGE)
        .flat_map(|(_, batch)| batch.iter().skip(1).copied())
        .collect();
    Ok([
        (cast::to_i64(STEPS) * (width + 1)) as f64 * NS_PER_S / elapsed as f64,
        micros(&writes, P99)?,
        median(rotations) / NS_PER_US,
        micros(&points, P99)?,
        micros(&points, P999)?,
        micros(&early, P99)?,
        int(&first, "minor"),
        int(&first, "major"),
    ])
}

/// The chart of this experiment, from its archived table.
///
/// # Errors
///
/// When the table is not the complete run this chart draws. The message names the first difference.
pub fn build(table: &Table) -> Outcome {
    let rows: Vec<Row<'_>> = table.rows().collect();
    let mut runs: BTreeMap<Key<'_>, Run> = BTreeMap::new();
    for chunk in rows.chunk_by(|a, b| key(a) == key(b)) {
        let key = key(&chunk[0]);
        ensure(chunk.len() == STEPS && !runs.contains_key(&key), || {
            format!("process {key:?} has {} adjacent rows", chunk.len())
        })?;
        runs.insert(key, run(key.0, chunk)?);
    }
    let expected = WIDTHS.len() * POLICIES.len() * cast::to_usize(ROUNDS);
    ensure(runs.len() == expected, || {
        format!("expected {expected} processes, found {}", runs.len())
    })?;
    let trials = |width, policy| -> Result<Vec<Run>, String> {
        (1..=ROUNDS)
            .map(|round| {
                runs.get(&(width, policy, round))
                    .copied()
                    .ok_or_else(|| format!("no process {width} / {policy} / {round}"))
            })
            .collect()
    };
    let scale = BAR / longest(runs.values().map(|run| run[POINT_P99]))?;
    let mut notes = String::from(
        "|読取数 / 方式|ops/s 中央 [最小–最大]|対lazy勝数|書込p99|切替時書込中央値|検索p99|検索p99.9|切替直後p99|minor / major|\n",
    );
    writeln!(notes, "|---|{}", "---:|".repeat(8)).expect("write to a string");
    let mut svg = Svg::new([
        r##"<svg xmlns="http://www.w3.org/2000/svg" width="720" height="290" font-family="sans-serif" fill="#193449">"##,
        r#"<rect width="100%" height="100%" fill="white"/>"#,
        r#"<text x="16" y="26">Point p99 (µs) · median of 24 runs · lower is better</text>"#,
    ]);
    let mut y = FIRST_Y;
    for width in WIDTHS {
        let rate = |run: &Run| run[RATE];
        let base: Vec<f64> = trials(width, POLICIES[0].0)?.iter().map(rate).collect();
        for (index, (policy, color)) in POLICIES.into_iter().enumerate() {
            let trials = trials(width, policy)?;
            let rates: Vec<f64> = trials.iter().map(rate).collect();
            let wins = match index {
                0 => "—".to_owned(),
                _ => rates
                    .iter()
                    .zip(&base)
                    .filter(|(rate, base)| rate > base)
                    .count()
                    .to_string(),
            };
            let [_, write, rotation, point, tail, early, minor, major] = medians(&trials);
            writeln!(
                notes,
                "|{width} / {policy}|{}|{wins}|{write:.1}|{rotation:.1}|{point:.2}|{tail:.2}|{early:.2}|{} / {}|",
                Span::of(&rates).square(|x| grouped(x, 0)),
                general(minor),
                general(major),
            )
            .expect("write to a string");
            svg.push(ROW.line(
                y,
                &format!("{width} / {policy}"),
                scale * point,
                color,
                &format!("{point:.2}"),
            ));
            y += ROW_STEP;
        }
        y += GROUP_GAP;
    }
    Ok(Chart {
        svg: svg.finish("</svg>"),
        notes,
    })
}
