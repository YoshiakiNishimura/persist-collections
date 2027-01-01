//! Warming a bounded prefix of the file before point reads: total time from
//! launch through verification and exit, for two read plans, two key layouts
//! and three amounts of warming. Each bar is the median of six rounds; every
//! round runs all arms on one trace, so arms are compared round by round.
//!
//! The reverse-range experiment has the same table and arms, but its second
//! arm warms the tail of the range rather than more than the memory cap.
use super::{
    Chart, Entry, Outcome,
    bars::{Bars, Index, per, wins},
    ensure,
};
use crate::cast;
use crate::{
    pyfmt::grouped,
    stats::{largest, median, smallest},
    svg::Svg,
    table::{Row, Table},
};
use persist_collections::group_by;
use std::fmt::Write;

pub const ENTRY: Entry = Entry {
    name: "bounded-prefix",
    inputs: &["measurements/ram390.csv"],
    output: "measurements/ram390.svg",
    build: |tables| build(&tables[0], Range::Forward),
};

pub const REVERSE: Entry = Entry {
    name: "bounded-prefix-reverse",
    inputs: &["measurements/ram391.csv"],
    output: "measurements/ram391.svg",
    build: |tables| build(&tables[0], Range::Reverse),
};

/// Which experiment the table holds.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Range {
    /// Arms: no warming, the whole file, a quarter of the cap.
    Forward,
    /// Arms: no warming, the tail of the range, the prefix of the range.
    Reverse,
}

const PLANS: [&str; 2] = ["pread", "mapped"];
const LAYOUTS: [&str; 2] = ["clustered", "scattered"];
/// Bar colour of each warming arm, by the value of the `warmed` column.
const COLORS: [&str; 3] = ["#647585", "#b44f20", "#00746c"];
const ROUNDS: i64 = 6;
/// The bounded arm warms this fraction of the memory cap.
const CAP_SHARE: i64 = 4;
/// The two measured passes of one process.
const PASSES: [&str; 2] = ["1", "2"];
const NS_PER_MS: f64 = 1e6;
const NS_PER_US: f64 = 1e3;
const MS_PER_S: i64 = 1000;
const BYTES_PER_KIB: f64 = 1024.0;

// Pixel geometry of the archived chart.
const BARS: Bars = Bars {
    label_x: 15,
    bar_x: 265,
    rise: 16,
    thickness: 20,
    gap: 10,
};
/// Length of the longest bar.
const FULL: f64 = 430.0;
const FIRST_ROW: i64 = 66;
const ROW_STEP: i64 = 38;
/// Extra space after the three arms of a layout.
const LAYOUT_GAP: i64 = 10;

impl Range {
    fn names(self) -> [&'static str; 3] {
        match self {
            Range::Forward => ["lazy", "full", "bounded"],
            Range::Reverse => ["lazy", "tail", "prefix"],
        }
    }

    /// Whether the warmed size of a row fits its arm.
    fn sized(self, arm: i64, size: i64, cap: i64) -> bool {
        let share = cap.div_euclid(CAP_SHARE);
        match (self, arm) {
            (_, 0) => size == 0,
            (Range::Forward, 1) => size > cap,
            (Range::Forward, 2) | (Range::Reverse, _) => size == share,
            (Range::Forward, _) => false,
        }
    }
}

/// Reject rows that do not describe a clean, cold, correctly sized run.
fn admit(row: Row<'_>, range: Range) -> Result<(), String> {
    let arm = row.int("warmed");
    let (size, cap) = (row.int("prefix_bytes"), row.int("cap_bytes"));
    ensure(range.sized(arm, size, cap), || {
        format!("arm {arm} warmed {size} bytes under a cap of {cap}")
    })?;
    ensure(
        row.get("oom_kill") == "0" && row.get("resident_before") == "0",
        || "a run was killed for memory or started with cached pages".into(),
    )
}

/// The row of one pass of a process.
fn pass<'a>(pair: &[Row<'a>], name: &str) -> Result<Row<'a>, String> {
    pair.iter()
        .copied()
        .find(|r| r.get("pass") == name)
        .ok_or_else(|| format!("a run lacks pass {name}"))
}

/// Six rounds of one plan, layout and arm.
struct Arm {
    /// Total milliseconds of each round.
    elapsed: Vec<f64>,
    /// Lookups per second over the total time.
    rates: Vec<f64>,
    /// Milliseconds spent warming.
    prep: Vec<f64>,
    /// 99th percentile lookup time of each pass, µs.
    tails: Vec<f64>,
    /// KiB read per lookup.
    io: Vec<f64>,
}

fn arm(pairs: &[&[Row<'_>]]) -> Result<Arm, String> {
    let mut out = Arm {
        elapsed: Vec::new(),
        rates: Vec::new(),
        prep: Vec::new(),
        tails: Vec::new(),
        io: Vec::new(),
    };
    for pair in pairs {
        let (a, b) = (pass(pair, PASSES[0])?, pass(pair, PASSES[1])?);
        ensure(a.get("total_ns") == b.get("total_ns"), || {
            "the passes of one process report different totals".into()
        })?;
        let count = a.int("count") + b.int("count");
        let elapsed = a.int("total_ns") as f64 / NS_PER_MS;
        out.elapsed.push(elapsed);
        out.rates.push(per((count * MS_PER_S) as f64, elapsed)?);
        out.prep.push(a.int("prefix_ns") as f64 / NS_PER_MS);
        out.tails
            .extend([a, b].map(|r| r.int("p99_ns") as f64 / NS_PER_US));
        out.io.push(per(
            (a.int("io_bytes") + b.int("io_bytes")) as f64 / BYTES_PER_KIB,
            count as f64,
        )?);
    }
    Ok(out)
}

/// The chart of this experiment, from its archived table.
///
/// # Errors
///
/// When the table is not the complete run this chart draws. The message names the first difference.
pub fn build(table: &Table, range: Range) -> Outcome {
    let traces = group_by(table.rows(), |r| (r.get("layout"), r.get("round")));
    for ((layout, round), rows) in traces.iter() {
        ensure(
            rows.iter()
                .all(|r| r.get("trace_sha256") == rows[0].get("trace_sha256")),
            || format!("{layout} round {round} ran different traces"),
        )?;
    }
    for row in table.rows() {
        admit(row, range)?;
    }
    let grouped_rows = group_by(table.rows(), |r| {
        (
            r.get("plan"),
            r.get("layout"),
            r.get("round").to_owned(),
            r.int("warmed"),
        )
    });
    for (key, pair) in grouped_rows.iter() {
        let distinct = group_by(pair.iter(), |r| r.get("pass")).counts().len();
        ensure(distinct == pair.len(), || format!("{key:?} repeats a pass"))?;
    }
    let runs = Index::new(grouped_rows.iter());
    let arms = COLORS.len();
    let expected = PLANS.len() * LAYOUTS.len() * arms * cast::to_usize(ROUNDS);
    let rounds = LAYOUTS.len() * cast::to_usize(ROUNDS);
    ensure(
        runs.len() == expected && traces.counts().len() == rounds,
        || format!("expected {expected} runs over {rounds} traces"),
    )?;
    let slowest = runs
        .classes()
        .map(|pair| Ok(pass(pair, PASSES[0])?.int("total_ns") as f64 / NS_PER_MS))
        .collect::<Result<Vec<_>, String>>()?;
    let scale = per(FULL, largest(slowest))?;
    let mut svg = Svg::new([
        r##"<svg xmlns="http://www.w3.org/2000/svg" width="800" height="550" font-family="sans-serif" fill="#12364b">"##,
        r#"<rect width="100%" height="100%" fill="white"/>"#,
        r#"<text x="16" y="28">Launch through verification and exit (ms) · median of six · lower is better</text>"#,
    ]);
    let mut notes = String::from(
        "|方式 / 最初の配置 / 準備|総時間 ms [最小–最大]|件/s|準備 ms|検索p99 µs|検索KiB/件|需要時より短縮|\n|---|---:|---:|---:|---:|---:|---:|\n",
    );
    let mut y = FIRST_ROW;
    for plan in PLANS {
        for layout in LAYOUTS {
            let mut lazy: Option<Vec<f64>> = None;
            for (mode, (name, color)) in range.names().into_iter().zip(COLORS).enumerate() {
                let pairs = (1..=ROUNDS)
                    .map(|round| runs.get(&(plan, layout, round.to_string(), cast::to_i64(mode))))
                    .collect::<Result<Vec<_>, _>>()?;
                let seen = arm(&pairs)?;
                // The unwarmed arm is the baseline of the two that follow it.
                let shorter = match &lazy {
                    None => "—".to_owned(),
                    Some(base) => wins(&seen.elapsed, base, |t, u| t < u).to_string(),
                };
                let label = format!("{plan} / {layout} / {name}");
                let t = median(seen.elapsed.iter().copied());
                writeln!(
                    notes,
                    "|{label}|{t:.1} [{:.1}–{:.1}]|{}|{:.1}|{:.1}|{:.2}|{shorter}|",
                    smallest(seen.elapsed.iter().copied()),
                    largest(seen.elapsed.iter().copied()),
                    grouped(median(seen.rates.iter().copied()), 0),
                    median(seen.prep.iter().copied()),
                    median(seen.tails.iter().copied()),
                    median(seen.io.iter().copied()),
                )
                .expect("write to a string");
                svg.push(BARS.line(y, &label, scale * t, color, &format!("{t:.1}")));
                y += ROW_STEP;
                lazy.get_or_insert(seen.elapsed);
            }
            y += LAYOUT_GAP;
        }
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
    fn warmed_size_must_fit_the_arm() {
        const CAP: i64 = 1 << 20;
        assert!(Range::Forward.sized(0, 0, CAP));
        assert!(!Range::Forward.sized(0, 1, CAP));
        assert!(Range::Forward.sized(1, CAP + 1, CAP));
        assert!(!Range::Forward.sized(1, CAP, CAP));
        assert!(Range::Forward.sized(2, CAP / 4, CAP));
        assert!(!Range::Forward.sized(3, 0, CAP));
        assert!(Range::Reverse.sized(1, CAP / 4, CAP));
        assert!(Range::Reverse.sized(2, CAP / 4, CAP));
        assert!(!Range::Reverse.sized(1, CAP + 1, CAP));
    }

    #[test]
    fn a_round_combines_both_passes() {
        let table = Table::parse(
            "pass,total_ns,count,prefix_ns,p99_ns,io_bytes\n2,4000000,300,1,7000,2048\n1,4000000,100,2000000,5000,2048\n",
        );
        let rows: Vec<Row<'_>> = table.rows().collect();
        let seen = arm(&[&rows]).unwrap();
        assert_eq!(seen.elapsed, [4.0]);
        assert_eq!(seen.rates, [100_000.0]);
        assert_eq!(seen.prep, [2.0]);
        assert_eq!(seen.tails, [5.0, 7.0]);
        assert_eq!(seen.io, [0.01]);
        assert!(arm(&[&rows[..1]]).is_err());
    }
}
