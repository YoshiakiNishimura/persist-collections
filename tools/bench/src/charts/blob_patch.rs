//! Synchronous aligned patches of a 1 MiB object: patches per second when
//! the object is stored whole and when it is stored in 4 KiB chunks, for each
//! engine. A trial is one process that applies 24 patches of one trace; a bar
//! is the median rate of ten trials.
use super::{
    Chart, Entry, Outcome,
    bars::{Bars, Index, per, wins},
    ensure,
};
use crate::cast;
use crate::{
    pyfmt::grouped,
    stats::{largest, median, median_int, smallest, sum_compensated},
    svg::Svg,
    table::{Row, Table},
};
use persist_collections::group_by;
use std::fmt::Write;

pub const ENTRY: Entry = Entry {
    name: "blob-patch",
    inputs: &["measurements/blob404.csv"],
    output: "measurements/blob404.svg",
    build: |tables| build(&tables[0]),
};

const ENGINES: [&str; 5] = ["pc", "sqlite", "redb", "rocksdb", "lmdb"];

/// One storage unit of the object: its chunk size, name and bar colour.
struct Unit {
    chunk: i64,
    name: &'static str,
    color: &'static str,
}

/// The whole object in one value: the baseline of each engine.
const WHOLE: Unit = Unit {
    chunk: 1 << 20,
    name: "1 MiB",
    color: "#64788b",
};
/// One value per 4 KiB page, so a patch rewrites only the pages it touches.
const PAGED: Unit = Unit {
    chunk: 4096,
    name: "4 KiB",
    color: "#007769",
};

/// Trials per engine and unit; the trial number seeds the trace.
const TRIALS: i64 = 10;
/// Patches applied by one trial.
const PATCHES: usize = 24;
const NS_PER_US: f64 = 1e3;
const US_PER_S: f64 = 1e6;
const NS_PER_S: f64 = 1e9;
const BYTES_PER_MIB: f64 = 1_048_576.0;

// Pixel geometry of the archived chart.
const BARS: Bars = Bars {
    label_x: 16,
    bar_x: 192,
    rise: 18,
    thickness: 22,
    gap: 9,
};
/// Length of the longest bar.
const FULL: f64 = 500.0;
const FIRST_ROW: i64 = 77;
const ROW_STEP: i64 = 40;
/// Extra space after the two rows of an engine.
const ENGINE_GAP: i64 = 12;

/// What ten trials of one engine and unit show.
struct Summary {
    /// Patches per second of each trial, in trial order.
    rates: Vec<f64>,
    /// Median over trials of the median patch time, µs.
    p50: f64,
    /// Median over trials of the slowest patch, µs.
    worst: f64,
    /// Median file size after the trial, MiB.
    length: f64,
    /// Median count of blocks written, printed like Python's `:g`.
    blocks: String,
}

fn summarize(trials: &[&[Row<'_>]]) -> Result<Summary, String> {
    let latencies: Vec<Vec<f64>> = trials
        .iter()
        .map(|trial| {
            trial
                .iter()
                .map(|r| r.int("ns") as f64 / NS_PER_US)
                .collect()
        })
        .collect();
    let rates = latencies
        .iter()
        .map(|t| {
            per(
                t.len() as f64 * US_PER_S,
                sum_compensated(t.iter().copied()),
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(Summary {
        rates,
        p50: median(latencies.iter().map(|t| median(t.iter().copied()))),
        worst: median(latencies.iter().map(|t| largest(t.iter().copied()))),
        length: median_int(trials.iter().map(|t| t[0].int("final_bytes"))).f64() / BYTES_PER_MIB,
        blocks: median_int(trials.iter().map(|t| t[0].int("output_blocks"))).general(),
    })
}

/// The paged rate over the whole-object rate, trial by trial: the median
/// factor and in how many trials the paged unit was faster.
fn advantage(paged: &[f64], whole: &[f64]) -> Result<String, String> {
    let factors = paged
        .iter()
        .zip(whole)
        .map(|(a, b)| per(*a, *b))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(format!(
        "{:.2} / {}/{TRIALS}",
        median(factors.iter().copied()),
        wins(paged, whole, |a, b| a / b > 1.0)
    ))
}

/// The chart of this experiment, from its archived table.
///
/// # Errors
///
/// When the table is not the complete run this chart draws. The message names the first difference.
pub fn build(table: &Table) -> Outcome {
    for (seed, rows) in group_by(table.rows(), |r| r.int("round")).iter() {
        ensure(
            rows.iter()
                .all(|r| r.get("sha256") == rows[0].get("sha256")),
            || format!("trial {seed} ran different traces"),
        )?;
    }
    let grouped_rows = group_by(table.rows(), |r| {
        (r.get("engine"), r.int("chunk"), r.int("round"))
    });
    let runs = Index::new(grouped_rows.iter());
    let expected = ENGINES.len() * 2 * cast::to_usize(TRIALS);
    ensure(
        runs.len() == expected && runs.classes().all(|t| t.len() == PATCHES),
        || format!("expected {expected} trials of {PATCHES} patches"),
    )?;
    let fastest =
        largest(runs.classes().map(|t| {
            PATCHES as f64 * NS_PER_S / t.iter().map(|r| r.int("ns")).sum::<i64>() as f64
        }));
    let scale = per(FULL, fastest)?;
    let mut svg = Svg::new([
        r##"<svg xmlns="http://www.w3.org/2000/svg" width="850" height="535" font-family="sans-serif" fill="#18344a">"##,
        r#"<rect width="100%" height="100%" fill="white"/>"#,
        r#"<text x="16" y="32">Synchronous aligned patches/s · 1 MiB object · median of ten trials</text>"#,
    ]);
    let mut notes = String::from(
        "|方式 / 単位|更新/s 中央 [最小–最大]|p50 / 最大 µs|終了後 MiB|出力ブロック数|対全体 倍率 / 勝数|\n|---|---:|---:|---:|---:|---:|\n",
    );
    let mut y = FIRST_ROW;
    for engine in ENGINES {
        let of = |unit: &Unit| {
            let trials = (0..TRIALS)
                .map(|seed| runs.get(&(engine, unit.chunk, seed)))
                .collect::<Result<Vec<_>, _>>()?;
            summarize(&trials)
        };
        let whole = of(&WHOLE)?;
        let paged = of(&PAGED)?;
        let ratio = advantage(&paged.rates, &whole.rates)?;
        for (unit, summary, ratio) in [(&WHOLE, &whole, "—"), (&PAGED, &paged, ratio.as_str())] {
            let rate = median(summary.rates.iter().copied());
            let label = format!("{engine} / {}", unit.name);
            writeln!(
                notes,
                "|{label}|{} [{}–{}]|{} / {}|{:.2}|{}|{ratio}|",
                grouped(rate, 0),
                grouped(smallest(summary.rates.iter().copied()), 0),
                grouped(largest(summary.rates.iter().copied()), 0),
                grouped(summary.p50, 0),
                grouped(summary.worst, 0),
                summary.length,
                summary.blocks,
            )
            .expect("write to a string");
            svg.push(BARS.line(y, &label, rate * scale, unit.color, &grouped(rate, 0)));
            y += ROW_STEP;
        }
        y += ENGINE_GAP;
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
    fn advantage_is_paired_by_trial() {
        let whole = [100.0, 200.0, 400.0];
        let paged = [300.0, 100.0, 800.0];
        // Factors 3, 0.5 and 2: median 2, two trials faster.
        assert_eq!(advantage(&paged, &whole).unwrap(), "2.00 / 2/10");
        assert!(advantage(&paged, &[0.0, 1.0, 1.0]).is_err());
    }

    #[test]
    fn a_trial_is_reduced_before_trials_are_compared() {
        let table = Table::parse(
            "ns,final_bytes,output_blocks\n1000,1048576,7\n3000,0,0\n2000,2097152,8\n2000,0,0\n",
        );
        let rows: Vec<Row<'_>> = table.rows().collect();
        let summary = summarize(&[&rows[..2], &rows[2..]]).unwrap();
        assert_eq!(summary.rates, [500_000.0, 500_000.0]);
        assert_eq!((summary.p50, summary.worst), (2.0, 2.5));
        assert_eq!((summary.length, summary.blocks.as_str()), (1.5, "7.5"));
    }
}
