//! Launch-to-exit time of a process that reads on demand against one that
//! warms the file first, paired by trace. The time includes the optional
//! preload and the verification of every value read.
use super::{
    Chart, Entry, Outcome, ensure,
    parts::{LAYOUTS, NS_PER_MS, NS_PER_S, Span, has},
};
use crate::cast;
use crate::{
    pyfmt::{grouped, grouped_int},
    stats::median,
    svg::Svg,
    table::{Row, Table},
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
};

pub const ENTRY: Entry = Entry {
    name: "startup",
    inputs: &["measurements/ram374.csv"],
    output: "measurements/ram374.svg",
    build: |tables| build(&tables[0]),
};

/// Archived pairs besides the one in `ENTRY`: chart name, CSV, SVG.
pub const ARCHIVED: &[[&str; 3]] = &[
    [
        "startup",
        "measurements/ram375.csv",
        "measurements/ram375.svg",
    ],
    [
        "startup",
        "measurements/ram376-128.csv",
        "measurements/ram376-128.svg",
    ],
    [
        "startup",
        "measurements/ram376-512.csv",
        "measurements/ram376-512.svg",
    ],
    [
        "startup",
        "measurements/ram376-2048.csv",
        "measurements/ram376-2048.svg",
    ],
    [
        "startup",
        "measurements/ram376-8192.csv",
        "measurements/ram376-8192.svg",
    ],
    [
        "startup",
        "measurements/ram377-128.csv",
        "measurements/ram377-128.svg",
    ],
    [
        "startup",
        "measurements/ram377-512.csv",
        "measurements/ram377-512.svg",
    ],
    [
        "startup",
        "measurements/ram377-2048.csv",
        "measurements/ram377-2048.svg",
    ],
];

const ENGINES: &[&str] = &[
    "pread",
    "mapped",
    "lmdb-random",
    "redb",
    "sqlite",
    "rocksdb",
];
/// Plans of the experiments that read a prefix of the file before the trace.
const PREFIXED: &[&str] = &["pread", "mapped"];
/// The plan whose cold run defines the trace of a round and layout.
const REFERENCE: &str = "pread";
const ROUNDS: i64 = 6;
/// Cold and warmed, as the `warmed` column writes them, with bar colours.
const ARMS: [(i64, &str); 2] = [(0, "#aa481e"), (1, "#007462")];
/// A process answers its trace twice and reports a row per pass.
const PASSES: [i64; 2] = [1, 2];
/// One trace per round and layout.
const TRACES: usize = 12;
/// Fields of a calibration record: memory budget, page touches, cold and hot
/// cost of a touch, and the fixed cost of the prefix read.
const CALIBRATION_FIELDS: usize = 5;
/// Pixel width of the longest bar.
const BAR: f64 = 620.0;
const BAR_X: f64 = 170.0;
const FIRST_Y: u32 = 83;
const ROW_STEP: u32 = 60;
/// Distance between the two bars of a plan.
const ARM_STEP: u32 = 22;
/// Text baselines below the top of a row and of a bar.
const LABEL_BASELINE: u32 = 25;
const VALUE_BASELINE: u32 = 14;
/// Document height and footer baseline for six plans and for two.
const SIZES: [(u32, u32); 2] = [(492, 467), (252, 227)];

type Key<'a> = (&'a str, i64, &'a str, i64, i64);

/// Check a row of an experiment that reads a prefix before the trace.
fn prefix(row: &Row<'_>, calibrated: bool) -> Result<(), String> {
    let warmed = row.get("warmed") == "1";
    let size = row.int("prefix_bytes");
    if calibrated {
        let fields: Vec<i64> = row
            .get("calibration")
            .split(',')
            .map(|field| field.trim().parse())
            .collect::<Result<_, _>>()
            .map_err(|e| format!("calibration: {e}"))?;
        ensure(fields.len() == CALIBRATION_FIELDS, || {
            format!("calibration has {} fields", fields.len())
        })?;
        let [budget, touches, cold, hot, setup] = fields[..] else {
            unreachable!("length checked above")
        };
        ensure(budget >= row.int("db_bytes"), || {
            "the calibration budget is smaller than the file".to_owned()
        })?;
        // The policy reads a prefix exactly when the saving exceeds its cost.
        ensure(
            (size != 0) == (warmed && touches * (cold - hot) > setup),
            || "the prefix decision contradicts its calibration".to_owned(),
        )?;
    }
    ensure(
        row.int("prefix_ns") <= row.int("open_ns")
            && (calibrated || (size > 0) == (row.int("warmed") != 0)),
        || "the prefix read is part of the open and happens only when warmed".to_owned(),
    )
}

/// The chart of this experiment, from its archived table.
///
/// # Errors
///
/// When the table is not the complete run this chart draws. The message names the first difference.
pub fn build(table: &Table) -> Outcome {
    let rows: Vec<Row<'_>> = table.rows().collect();
    ensure(!rows.is_empty(), || "the table has no rows".to_owned())?;
    let prefixed = has(table, "prefix_ns");
    let calibrated = has(table, "calibration");
    let plans = if prefixed { PREFIXED } else { ENGINES };
    if prefixed {
        if !calibrated {
            let sizes: BTreeSet<i64> = rows
                .iter()
                .filter(|row| row.get("warmed") == "1")
                .map(|row| row.int("prefix_bytes"))
                .collect();
            ensure(
                sizes.len() == 1 && sizes.first().is_some_and(|size| *size > 0),
                || "warmed processes must read one prefix size".to_owned(),
            )?;
        }
        for row in &rows {
            prefix(row, calibrated)?;
        }
    }
    let runs: BTreeMap<Key<'_>, Row<'_>> = rows
        .iter()
        .map(|row| {
            let key = (
                row.get("plan"),
                row.int("round"),
                row.get("layout"),
                row.int("warmed"),
                row.int("pass"),
            );
            (key, *row)
        })
        .collect();
    let get = |key: Key<'_>| {
        runs.get(&key)
            .copied()
            .ok_or_else(|| format!("no row for {key:?}"))
    };
    let cases = plans.len() * cast::to_usize(ROUNDS) * LAYOUTS.len() * ARMS.len();
    ensure(
        runs.len() == rows.len() && rows.len() == PASSES.len() * cases,
        || {
            format!(
                "expected {} distinct rows, found {}",
                PASSES.len() * cases,
                rows.len()
            )
        },
    )?;
    ensure(
        rows.iter()
            .map(|row| (row.get("count"), row.get("cap_bytes")))
            .collect::<BTreeSet<_>>()
            .len()
            == 1,
        || "processes differ in lookups or memory limit".to_owned(),
    )?;
    let traces: BTreeSet<&str> = rows.iter().map(|row| row.get("trace_sha256")).collect();
    ensure(traces.len() == TRACES, || {
        format!("expected {TRACES} traces, found {}", traces.len())
    })?;
    for &plan in plans {
        for round in 1..=ROUNDS {
            for layout in LAYOUTS {
                for (warmed, _) in ARMS {
                    let a = get((plan, round, layout, warmed, PASSES[0]))?;
                    let b = get((plan, round, layout, warmed, PASSES[1]))?;
                    let case = || format!("{plan} / {round} / {layout} / {warmed}");
                    ensure(
                        ["trace_sha256", "total_ns", "warmup_ns", "process_ns"]
                            .iter()
                            .all(|column| a.get(column) == b.get(column)),
                        || format!("{}: the passes describe different processes", case()),
                    )?;
                    let reference = get((REFERENCE, round, layout, ARMS[0].0, PASSES[0]))?;
                    ensure(
                        a.get("trace_sha256") == reference.get("trace_sha256"),
                        || format!("{}: not the trace of its round and layout", case()),
                    )?;
                    ensure(
                        a.int("total_ns") == a.int("warmup_ns") + a.int("process_ns"),
                        || format!("{}: total is not warmup plus process", case()),
                    )?;
                    ensure(
                        a.int("process_ns")
                            >= a.int("open_ns") + a.int("read_ns") + b.int("read_ns"),
                        || format!("{}: the process is shorter than its parts", case()),
                    )?;
                    ensure(
                        [a, b].iter().all(|row| {
                            ["max_events", "oom_kill", "resident_before"]
                                .iter()
                                .all(|column| row.get(column) == "0")
                        }),
                        || format!("{}: hit its limit or started cached", case()),
                    )?;
                }
            }
        }
    }

    let count = cast::to_i64(PASSES.len()) * rows[0].int("count");
    let legend = match (prefixed, calibrated) {
        (_, true) => "Calibrated policy",
        (true, false) => "Process including prefix read",
        (false, false) => "Preload + process",
    };
    let (height, footer) = SIZES[usize::from(prefixed)];
    let mut svg = Svg::new([
        format!(r#"<svg xmlns="http://www.w3.org/2000/svg" width="960" height="{height}">"#),
        r##"<rect width="100%" height="100%" fill="#f7fafc"/>"##.to_owned(),
        r##"<g font-family="sans-serif" fill="#183348" font-size="14">"##.to_owned(),
        format!(
            r#"<text x="24" y="32" font-size="20">Total time · {} verified point reads · median of 12 runs</text>"#,
            grouped_int(count)
        ),
        r##"<text x="24" y="60" fill="#aa481e">On demand</text>"##.to_owned(),
        format!(r##"<text x="164" y="60" fill="#007462">{legend}</text>"##),
    ]);
    let longest = rows
        .iter()
        .map(|row| row.int("total_ns"))
        .max()
        .unwrap_or(0);
    ensure(longest > 0, || "no process took any time".to_owned())?;
    let scale = BAR / longest as f64;
    let mut notes = String::new();
    let ms = |ns: f64| grouped(ns / NS_PER_MS, 0);
    for (i, &plan) in plans.iter().enumerate() {
        let y = FIRST_Y + ROW_STEP * cast::to_u32(i);
        svg.push(format!(
            r#"<text x="24" y="{}">{plan}</text>"#,
            y + LABEL_BASELINE
        ));
        let mut totals = Vec::new();
        let mut cells = Vec::new();
        for (slot, (warmed, color)) in ARMS.into_iter().enumerate() {
            let group = (1..=ROUNDS)
                .flat_map(|round| LAYOUTS.map(|layout| (round, layout)))
                .map(|(round, layout)| get((plan, round, layout, warmed, PASSES[0])))
                .collect::<Result<Vec<_>, _>>()?;
            let times: Vec<f64> = group.iter().map(|row| row.int("total_ns") as f64).collect();
            let span = Span::of(&times);
            let rate = median(times.iter().map(|ns| count as f64 * NS_PER_S / ns));
            cells.push(format!("{}|{}", span.round(ms), grouped(rate, 0)));
            if warmed != 0 {
                let column = if prefixed { "prefix_ns" } else { "warmup_ns" };
                let warm = median(group.iter().map(|row| row.int(column) as f64));
                cells.push(format!("{:.0}", warm / NS_PER_MS));
            }
            let width = span.median * scale;
            let top = y + ARM_STEP * cast::to_u32(slot);
            svg.push(format!(
                r#"<rect x="160" y="{top}" width="{width:.2}" height="18" fill="{color}"/>"#
            ));
            svg.push(format!(
                r#"<text x="{:.1}" y="{}">{} ms</text>"#,
                BAR_X + width,
                top + VALUE_BASELINE,
                ms(span.median)
            ));
            totals.push(times);
        }
        let ratios: Vec<f64> = totals[0]
            .iter()
            .zip(&totals[1])
            .map(|(a, b)| a / b)
            .collect();
        writeln!(
            notes,
            "|{plan}|{}|{:.2}×|{}/{}|",
            cells.join("|"),
            median(ratios.iter().copied()),
            ratios.iter().filter(|ratio| **ratio > 1.0).count(),
            ratios.len(),
        )
        .expect("write to a string");
    }
    Ok(Chart {
        svg: svg.finish(&format!(
            r#"<text x="24" y="{footer}">Both phase directions pooled. Includes launch, open, trace parsing, verification and exit. Excludes cgroup setup.</text></g></svg>"#
        )),
        notes,
    })
}
