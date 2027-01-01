//! Leaf order chosen from an earlier trace: end-to-end time when the hot key
//! region of the training trace and of the test trace are the same or differ.
//! A process trains on one trace and then runs the test trace twice; a bar is
//! the median of twelve rounds, and arms are compared round by round.
//!
//! Two experiments share the table. The first compares the stored order, an
//! unconditional rotation and a rotation predicted from the training trace.
//! The second compares the predicted rotation with one corrected while the
//! test trace runs.
use super::{
    Chart, Entry, Outcome,
    bars::{Bars, Index, per, wins},
    ensure,
};
use crate::cast;
use crate::{
    pyfmt::grouped,
    stats::{largest, median, median_int, smallest},
    svg::Svg,
    table::{Row, Table},
};
use persist_collections::group_by;
use std::fmt::Write;

pub const ENTRY: Entry = Entry {
    name: "leaf-heat",
    inputs: &["measurements/ram401.csv"],
    output: "measurements/ram401.svg",
    build: |tables| build(&tables[0], Study::Predicted),
};

pub const ONLINE: Entry = Entry {
    name: "leaf-heat-online",
    inputs: &["measurements/ram402.csv"],
    output: "measurements/ram402.svg",
    build: |tables| build(&tables[0], Study::Online),
};

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Study {
    /// Stored order, rotation, and rotation predicted from training.
    Predicted,
    /// Predicted rotation, rotation, and correction during the test trace.
    Online,
}

/// Hot region of the training trace and of the test trace.
const CASES: [&str; 4] = ["low", "high", "low-high", "high-low"];
/// The plan that always rotates, drawn between the baseline and the variant.
const ROTATE: &str = "rotate";
/// The plan that rotates when the training trace predicts a benefit.
const AUTO: &str = "auto";
/// Bar colours of the baseline, the rotation and the variant.
const COLORS: [&str; 3] = ["#65788a", "#3465b3", "#007660"];
const ROUNDS: i64 = 12;
/// Lookups in the training trace of every process.
const TRAINING: i64 = 128;
/// The test trace is run twice by each process.
const PASSES: usize = 2;
const NS_PER_MS: f64 = 1e6;
const NS_PER_US: f64 = 1e3;
const NS_PER_S: f64 = 1e9;
/// Bytes of both passes to KiB of one pass: 1024 bytes × 2 passes.
const BYTES_PER_KIB_PASS: f64 = 2048.0;

// Pixel geometry of the archived chart.
const BARS: Bars = Bars {
    label_x: 15,
    bar_x: 245,
    rise: 17,
    thickness: 21,
    gap: 10,
};
/// Length of the longest bar.
const FULL: f64 = 465.0;
const FIRST_ROW: i64 = 69;
const ROW_STEP: i64 = 38;
/// Extra space after the three plans of a case.
const CASE_GAP: i64 = 11;

impl Study {
    /// The baseline plan and the plan under study.
    fn plans(self) -> [&'static str; 3] {
        match self {
            Study::Predicted => ["forward", ROTATE, AUTO],
            Study::Online => [AUTO, ROTATE, "online"],
        }
    }

    fn heading(self) -> &'static str {
        match self {
            Study::Predicted => {
                "|履歴→本番 / 方式|回転数|観測 ms|総時間 ms [最小–最大]|検索/s|p99 µs|検索KiB/件|通常順より短縮|\n|---|---:|---:|---:|---:|---:|---:|---:|\n"
            }
            Study::Online => {
                "|履歴→本番 / 方式|補正回数|補正 ms|総時間 ms [最小–最大]|検索/s|p99 µs|検索KiB/件|履歴のみより短縮|最大遅延 ms|\n|---|---:|---:|---:|---:|---:|---:|---:|---:|\n"
            }
        }
    }
}

/// The two passes of one process.
type Pair<'a> = [Row<'a>; PASSES];

/// Median over rounds of a column of the first pass, in milliseconds.
fn first_ms(pairs: &[Pair<'_>], column: &str) -> f64 {
    median_int(pairs.iter().map(|[a, _]| a.int(column))).f64() / NS_PER_MS
}

/// How many rounds changed the leaf order, and what deciding cost, as text.
fn decision(study: Study, plan: &str, pairs: &[Pair<'_>]) -> (usize, String) {
    let count = |column: &str, changed: fn(i64) -> bool| {
        pairs.iter().filter(|[a, _]| changed(a.int(column))).count()
    };
    match study {
        Study::Online => (
            count("extra_bytes", |bytes| bytes > 0),
            format!("{:.2}", first_ms(pairs, "extra_ns")),
        ),
        Study::Predicted => {
            let turns = match plan {
                AUTO => count("predicted", |leaf| leaf != 0),
                ROTATE => pairs.len(),
                _ => 0,
            };
            (turns, format!("{:.1}", first_ms(pairs, "sample_ns")))
        }
    }
}

/// The training trace and the test trace a row ran, by digest.
fn traces<'a>(row: &Row<'a>) -> (&'a str, &'a str) {
    (row.get("prior_hash"), row.get("sha256"))
}

/// The chart of this experiment, from its archived table.
///
/// # Errors
///
/// When the table is not the complete run this chart draws. The message names the first difference.
pub fn build(table: &Table, study: Study) -> Outcome {
    for ((hot, round), rows) in group_by(table.rows(), |r| (r.get("hot"), r.int("round"))).iter() {
        ensure(rows.iter().all(|r| traces(r) == traces(&rows[0])), || {
            format!("{hot} round {round} ran different traces")
        })?;
    }
    ensure(table.rows().all(|r| r.int("training") == TRAINING), || {
        format!("every process must train on {TRAINING} lookups")
    })?;
    let grouped_rows = group_by(table.rows(), |r| {
        (r.get("hot"), r.int("round"), r.get("plan"))
    });
    let runs = Index::new(grouped_rows.iter());
    let plans = study.plans();
    let expected = CASES.len() * cast::to_usize(ROUNDS) * plans.len();
    ensure(
        runs.len() == expected && runs.classes().all(|pair| pair.len() == PASSES),
        || format!("expected {expected} processes of {PASSES} passes"),
    )?;
    let total = |row: &Row<'_>| row.int("total_ns") as f64 / NS_PER_MS;
    let scale = per(FULL, largest(runs.classes().map(|pair| total(&pair[0]))))?;
    let mut svg = Svg::new([
        r##"<svg xmlns="http://www.w3.org/2000/svg" width="830" height="570" font-family="sans-serif" fill="#18344a">"##,
        r#"<rect width="100%" height="100%" fill="white"/>"#,
        r#"<text x="15" y="30">Median end-to-end ms · prior to current hot region · lower is better</text>"#,
    ]);
    let mut notes = String::from(study.heading());
    let mut y = FIRST_ROW;
    for case in CASES {
        let mut baseline: Option<Vec<f64>> = None;
        for (plan, color) in plans.into_iter().zip(COLORS) {
            let pairs = (0..ROUNDS)
                .map(|round| {
                    let pair = runs.get(&(case, round, plan))?;
                    Ok([pair[0], pair[1]])
                })
                .collect::<Result<Vec<Pair<'_>>, String>>()?;
            let elapsed: Vec<f64> = pairs.iter().map(|[a, _]| total(a)).collect();
            let rates = pairs
                .iter()
                .map(|[a, b]| {
                    per(
                        (cast::to_i64(PASSES) * a.int("count")) as f64 * NS_PER_S,
                        (a.int("read_ns") + b.int("read_ns")) as f64,
                    )
                })
                .collect::<Result<Vec<_>, _>>()?;
            let p99 = median_int(pairs.iter().flatten().map(|r| r.int("p99_ns"))).f64() / NS_PER_US;
            let io = pairs
                .iter()
                .map(|[a, b]| {
                    per(
                        (a.int("io_bytes") + b.int("io_bytes")) as f64 / BYTES_PER_KIB_PASS,
                        a.int("count") as f64,
                    )
                })
                .collect::<Result<Vec<_>, _>>()?;
            let shorter = match &baseline {
                None => "—".to_owned(),
                Some(base) => wins(&elapsed, base, |t, u| t < u).to_string(),
            };
            let (turns, cost) = decision(study, plan, &pairs);
            let suffix = match study {
                Study::Online => format!("{:.2}|", first_ms(&pairs, "max_ns")),
                Study::Predicted => String::new(),
            };
            let ms = median(elapsed.iter().copied());
            let label = format!("{} / {plan}", case.replace('-', " → "));
            writeln!(
                notes,
                "|{label}|{turns}|{cost}|{ms:.1} [{:.1}–{:.1}]|{}|{p99:.1}|{:.3}|{shorter}|{suffix}",
                smallest(elapsed.iter().copied()),
                largest(elapsed.iter().copied()),
                grouped(median(rates), 0),
                median(io),
            )
            .expect("write to a string");
            svg.push(BARS.line(y, &label, scale * ms, color, &format!("{ms:.1}")));
            y += ROW_STEP;
            baseline.get_or_insert(elapsed);
        }
        y += CASE_GAP;
    }
    Ok(Chart {
        svg: svg.finish("</svg>"),
        notes,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decisions_are_counted_per_study() {
        let table = Table::parse(
            "predicted,sample_ns,extra_bytes,extra_ns\n3,2000000,0,0\n0,0,0,0\n0,4000000,4096,500000\n0,0,0,0\n",
        );
        let rows: Vec<Row<'_>> = table.rows().collect();
        let pairs = [[rows[0], rows[1]], [rows[2], rows[3]]];
        assert_eq!(decision(Study::Predicted, AUTO, &pairs), (1, "3.0".into()));
        assert_eq!(
            decision(Study::Predicted, ROTATE, &pairs),
            (2, "3.0".into())
        );
        assert_eq!(
            decision(Study::Predicted, "forward", &pairs),
            (0, "3.0".into())
        );
        assert_eq!(decision(Study::Online, AUTO, &pairs), (1, "0.25".into()));
    }
}
