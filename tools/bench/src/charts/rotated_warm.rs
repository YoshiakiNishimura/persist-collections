//! Warming a file forward or rotated towards the popular end of the key
//! space. One process per observation; total times are paired by trace.
use super::{
    Chart, Entry, Outcome, ensure,
    parts::{BYTES_PER_KIB, BarRow, NS_PER_MS, NS_PER_S, NS_PER_US, Span, longest, saving},
};
use crate::cast;
use crate::{
    pyfmt::{general, grouped},
    pyrandom::PyRandom,
    stats::median,
    svg::Svg,
    table::{Row, Table},
};
use std::{collections::BTreeMap, fmt::Write};

pub const ENTRY: Entry = Entry {
    name: "rotated-warm",
    inputs: &["measurements/ram399.csv"],
    output: "measurements/ram399.svg",
    build: |tables| build(&tables[0]),
};

/// Which end of the key space the trace prefers.
const SIDES: [&str; 2] = ["low", "high"];
/// Warming orders and their bar colours. The first is the baseline.
const PLANS: [(&str, &str); 2] = [("forward", "#57789a"), ("rotate", "#007e70")];
/// Rounds are numbered from zero.
const ROUNDS: i64 = 12;
/// Each process reads its trace twice and reports a row per pass.
const PASSES: usize = 2;
/// Seed of the bootstrap interval in the archived note.
const SEED: u64 = 399;
/// Pixel width of the longest bar.
const BAR: f64 = 480.0;
const ROW: BarRow = BarRow {
    label_x: 15,
    bar_x: 175,
    value_x: 185,
    rise: 20,
    height: 25,
};
const FIRST_Y: u32 = 83;
const ROW_STEP: u32 = 54;

fn total_ms(row: &Row<'_>) -> f64 {
    row.int("total_ns") as f64 / NS_PER_MS
}

/// The chart of this experiment, from its archived table.
///
/// # Errors
///
/// When the table is not the complete run this chart draws. The message names the first difference.
pub fn build(table: &Table) -> Outcome {
    let mut processes: BTreeMap<(&str, &str, i64), Vec<Row<'_>>> = BTreeMap::new();
    for row in table.rows() {
        processes
            .entry((row.get("hot"), row.get("plan"), row.int("round")))
            .or_default()
            .push(row);
    }
    let expected = SIDES.len() * PLANS.len() * cast::to_usize(ROUNDS);
    ensure(processes.len() == expected, || {
        format!("expected {expected} processes, found {}", processes.len())
    })?;
    let trials = |side, plan| -> Result<Vec<[Row<'_>; PASSES]>, String> {
        (0..ROUNDS)
            .map(|round| {
                processes
                    .get(&(side, plan, round))
                    .and_then(|rows| <[Row<'_>; PASSES]>::try_from(rows.as_slice()).ok())
                    .ok_or_else(|| format!("{side} / {plan} / {round} lacks its two passes"))
            })
            .collect()
    };
    let scale = BAR / longest(processes.values().map(|rows| total_ms(&rows[0])))?;
    let mut rng = PyRandom::new(SEED);
    let mut svg = Svg::new([
        r##"<svg xmlns="http://www.w3.org/2000/svg" width="820" height="290" font-family="sans-serif" fill="#17344b">"##,
        r#"<rect width="100%" height="100%" fill="white"/>"#,
        r#"<text x="15" y="32">Median process time including warmup, residency probe and verification (ms)</text>"#,
    ]);
    let mut notes = String::from(
        "|人気 / 順序|総時間 ms [最小–最大]|準備 ms|検索/s|p99 µs|検索KiB/件|不在ページ 全 / 先頭 / 末尾|\n|---|---:|---:|---:|---:|---:|---:|\n",
    );
    let mut remarks = Vec::new();
    let mut y = FIRST_Y;
    for side in SIDES {
        let forward = trials(side, PLANS[0].0)?;
        let mut base = Vec::new();
        for (index, (plan, color)) in PLANS.into_iter().enumerate() {
            let trials = trials(side, plan)?;
            let mid = |column| median(trials.iter().map(|[a, _]| a.int(column) as f64));
            let totals: Vec<f64> = trials.iter().map(|[a, _]| total_ms(a)).collect();
            let rates = trials.iter().map(|[a, b]| {
                (cast::to_i64(PASSES) * a.int("count")) as f64 * NS_PER_S
                    / (a.int("read_ns") + b.int("read_ns")) as f64
            });
            let io = trials.iter().map(|[a, b]| {
                (a.int("io_bytes") + b.int("io_bytes")) as f64
                    / (PASSES as f64 * BYTES_PER_KIB)
                    / a.int("count") as f64
            });
            let tail =
                median(trials.iter().flatten().map(|row| row.int("p99_ns") as f64)) / NS_PER_US;
            let span = Span::of(&totals);
            writeln!(
                notes,
                "|{side} / {plan}|{}|{:.1}|{}|{tail:.1}|{:.3}|{} / {} / {}|",
                span.square(|x| format!("{x:.1}")),
                mid("warm_ns") / NS_PER_MS,
                grouped(median(rates), 0),
                median(io),
                general(mid("missing")),
                general(mid("low_missing")),
                general(mid("high_missing")),
            )
            .expect("write to a string");
            svg.push(ROW.line(
                y,
                &format!("{side} / {plan}"),
                scale * span.median,
                color,
                &format!("{:.1}", span.median),
            ));
            y += ROW_STEP;
            if index == 0 {
                base = totals;
                continue;
            }
            for (round, ([a, _], [first, _])) in trials.iter().zip(&forward).enumerate() {
                ensure(a.get("sha256") == first.get("sha256"), || {
                    format!("{side} round {round}: the two orders read different traces")
                })?;
            }
            let saved = saving(&mut rng, &base, &totals);
            remarks.push(format!(
                "{side} は {}/{} 組で短縮。短縮時間の中央値 {:+.1} ms（95%区間 {:+.1}〜{:+.1}）。",
                saved.gains, saved.pairs, saved.median, saved.low, saved.high
            ));
        }
    }
    writeln!(notes, "\n{}", remarks.join(" ")).expect("write to a string");
    Ok(Chart {
        svg: svg.finish("</svg>"),
        notes,
    })
}
