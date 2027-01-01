//! Mixed writes and point reads: operations per second, median write time
//! and mean time of a read batch, per read width and engine or cache policy.
//!
//! A run is 128 steps; a step is one synchronous write followed by a batch
//! of `width` point reads. Each of twelve runs is reduced to its own
//! statistics first, and the table shows the median over runs, so every run
//! has equal weight. Quantiles are nearest-rank.
//!
//! Seven experiments share the table layout. They differ in the arms that
//! were compared, in the read widths and in the columns of the notes.
use super::{
    Chart, Entry, Outcome,
    bars::{Index, per},
    ensure,
};
use crate::cast;
use crate::{
    pyfmt::grouped,
    stats::{largest, median, nearest_rank, smallest},
    svg::Svg,
    table::{Row, Table},
};
use persist_collections::{group_by, sort_by};
use std::fmt::Write;

const fn entry(
    name: &'static str,
    stem: &'static [&'static str; 2],
    build: fn(&[Table]) -> Outcome,
) -> Entry {
    Entry {
        name,
        inputs: std::slice::from_ref(&stem[0]),
        output: stem[1],
        build,
    }
}

pub const ENGINES: Entry = entry(
    "points",
    &["measurements/points360.csv", "measurements/points360.svg"],
    |tables| build(&tables[0], Study::Engines),
);
pub const CACHE: Entry = entry(
    "points-cache",
    &["measurements/points361.csv", "measurements/points361.svg"],
    |tables| build(&tables[0], Study::Cache),
);
pub const REUSE: Entry = entry(
    "points-reuse",
    &["measurements/points362.csv", "measurements/points362.svg"],
    |tables| build(&tables[0], Study::Reuse),
);
pub const SKEW: Entry = entry(
    "points-skew",
    &["measurements/points378.csv", "measurements/points378.svg"],
    |tables| build(&tables[0], Study::Skew),
);
pub const PRIME: Entry = entry(
    "points-prime",
    &["measurements/points382.csv", "measurements/points382.svg"],
    |tables| build(&tables[0], Study::Prime),
);
pub const INHERIT: Entry = entry(
    "points-inherit",
    &["measurements/points383.csv", "measurements/points383.svg"],
    |tables| build(&tables[0], Study::Inherit),
);
pub const MAPPING: Entry = entry(
    "points-mapping",
    &["measurements/points387.csv", "measurements/points387.svg"],
    |tables| build(&tables[0], Study::Mapping),
);

/// The experiment a table belongs to.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Study {
    /// Uniform keys, two cache settings of this library against four engines.
    Engines,
    /// Cache policies after the first switch, with cache counters.
    Cache,
    /// Policies that reuse or carry cached pages.
    Reuse,
    /// Skewed keys, including batches of a single read.
    Skew,
    /// Skewed keys with a primed cache.
    Prime,
    /// Skewed keys with a primed cache and an inherited one.
    Inherit,
    /// Skewed keys with a mapped file and an inherited cache.
    Mapping,
}

/// Which columns the notes show.
#[derive(Clone, Copy, PartialEq)]
enum Report {
    /// Write and read quantiles and the share of time spent reading.
    Quantiles,
    /// Reads after the first switch and cache counters.
    Counters,
    /// Mean batch time in three phases of the run.
    Phases,
}

const OTHER_ENGINES: [&str; 4] = ["sqlite", "lmdb", "redb", "rocksdb"];
/// Arms in the cache study that keep no counters of their own.
const UNCOUNTED: [&str; 2] = ["redb", "lmdb"];

impl Study {
    fn skewed(self) -> bool {
        matches!(
            self,
            Study::Skew | Study::Prime | Study::Inherit | Study::Mapping
        )
    }

    /// Reads per step. The skewed studies added batches of one read.
    fn widths(self) -> &'static [i64] {
        if self.skewed() {
            &[1, 19, 99]
        } else {
            &[19, 99]
        }
    }

    /// The six arms, in chart order.
    fn plans(self) -> [&'static str; 6] {
        let against = |first, second| {
            let [a, b, c, d] = OTHER_ENGINES;
            [first, second, a, b, c, d]
        };
        match self {
            Study::Engines => against("plain", "branch"),
            Study::Cache => ["plain", "branch", "frozen", "hot", "lmdb", "redb"],
            Study::Reuse => ["frozen", "reuse", "carry", "hot", "keep", "move"],
            Study::Skew => against("plain", "move"),
            Study::Prime => against("prime", "move"),
            Study::Inherit => against("prime", "inherit"),
            Study::Mapping => against("mapping", "inherit"),
        }
    }

    fn report(self) -> Report {
        match self {
            Study::Cache => Report::Counters,
            Study::Reuse => Report::Phases,
            _ => Report::Quantiles,
        }
    }

    /// Height of the drawing: two or three blocks of six rows.
    fn height(self) -> u32 {
        if self.skewed() { 730 } else { 500 }
    }
}

const ROUNDS: i64 = 12;
/// Steps in a run.
const STEPS: usize = 128;
/// The cache policy first switches after this many steps; the reports split
/// a run at multiples of it.
const ROTATION: usize = 32;
const NS_PER_US: f64 = 1e3;
const NS_PER_S: f64 = 1e9;
/// Quantiles in thousandths.
const MEDIAN: usize = 500;
const P99: usize = 990;
const P999: usize = 999;
const THOUSAND: usize = 1000;

/// Nearest-rank quantile of nanosecond times, in µs.
fn quantile(times: &[i64], thousandths: usize) -> f64 {
    let ascending = sort_by(times.iter().copied(), Ord::cmp);
    nearest_rank(&ascending, thousandths, THOUSAND) as f64 / NS_PER_US
}

fn times(text: &str) -> Result<Vec<i64>, String> {
    text.split_whitespace()
        .map(|t| t.parse().map_err(|_| format!("{t:?} is not a time")))
        .collect()
}

/// An empty counter cell means the arm does not keep that counter.
fn counter(row: &Row<'_>, column: &str) -> i64 {
    if row.get(column).is_empty() {
        0
    } else {
        row.int(column)
    }
}

/// The measurements of one run, in step order.
struct Run {
    width: i64,
    writes: Vec<i64>,
    batches: Vec<i64>,
    /// Point read times of each step.
    points: Vec<Vec<i64>>,
    /// Time before the first step and after the last, inside the measured span.
    setup: i64,
    drain: i64,
}

impl Run {
    fn read(rows: &[Row<'_>], width: i64) -> Result<Self, String> {
        ensure(
            rows.iter()
                .map(|r| r.int("step"))
                .eq(1..=cast::to_i64(STEPS)),
            || format!("a run must list steps 1 to {STEPS} in order"),
        )?;
        let points = rows
            .iter()
            .map(|r| times(r.get("points_ns")))
            .collect::<Result<Vec<_>, _>>()?;
        let reads: usize = points.iter().map(Vec::len).sum();
        ensure(cast::to_i64(reads) == width * cast::to_i64(STEPS), || {
            format!("a run of width {width} lists {reads} reads")
        })?;
        Ok(Self {
            width,
            writes: rows.iter().map(|r| r.int("write_ns")).collect(),
            batches: rows.iter().map(|r| r.int("batch_ns")).collect(),
            points,
            setup: rows[0].int("setup_ns"),
            drain: rows[0].int("drain_ns"),
        })
    }

    fn reading(&self) -> i64 {
        self.batches.iter().sum()
    }

    fn duration(&self) -> i64 {
        self.writes.iter().sum::<i64>() + self.reading() + self.setup + self.drain
    }

    /// Operations per second, write quantiles (median, p99), read quantiles
    /// (median, p99, p99.9), mean batch µs and the share of time spent
    /// reading, in percent.
    fn summary(&self) -> Result<[f64; 8], String> {
        let all: Vec<i64> = self.points.concat();
        let duration = self.duration() as f64;
        let operations = (cast::to_i64(STEPS) * (self.width + 1)) as f64;
        Ok([
            per(operations * NS_PER_S, duration)?,
            quantile(&self.writes, MEDIAN),
            quantile(&self.writes, P99),
            quantile(&all, MEDIAN),
            quantile(&all, P99),
            quantile(&all, P999),
            self.reading() as f64 / (STEPS as f64 * NS_PER_US),
            per((100 * self.reading()) as f64, duration)?,
        ])
    }

    /// Mean batch µs before the first switch, up to step 64 and after it.
    fn phases(&self) -> [f64; 3] {
        let mean =
            |steps: &[i64]| steps.iter().sum::<i64>() as f64 / (steps.len() as f64 * NS_PER_US);
        [
            mean(&self.batches[..ROTATION]),
            mean(&self.batches[ROTATION..2 * ROTATION]),
            mean(&self.batches[2 * ROTATION..]),
        ]
    }

    /// Median read µs after the first switch.
    fn settled(&self) -> f64 {
        quantile(&self.points[ROTATION..].concat(), MEDIAN)
    }
}

/// Cache hits, misses and the largest cache size of one run. The counters
/// are summed over steps 64, 96 and 128: the last step of each later phase.
fn counters(rows: &[Row<'_>]) -> [f64; 3] {
    let last = || rows.iter().skip(2 * ROTATION - 1).step_by(ROTATION);
    let total = |column: &str| last().map(|r| counter(r, column)).sum::<i64>() as f64;
    let used = rows.iter().map(|r| counter(r, "bytes")).max().unwrap_or(0);
    [total("hits"), total("misses"), used as f64]
}

/// The median of position `i` over runs.
fn across<const N: usize>(runs: &[[f64; N]]) -> [f64; N] {
    std::array::from_fn(|i| median(runs.iter().map(|run| run[i])))
}

// Pixel geometry of the archived chart.
/// Left edges of the three bar columns.
const COLUMNS: [i64; 3] = [160, 425, 690];
/// Length of the longest bar of a column.
const FULL: f64 = 180.0;
const FIRST_ROW: usize = 45;
const ROW_STEP: usize = 36;
/// Rows per width; a gap follows each block.
const BLOCK: usize = 6;
const BLOCK_GAP: usize = 12;
/// Text baseline below the top of a bar.
const BASELINE: usize = 15;
/// Space between the end of a bar and its value.
const VALUE_GAP: f64 = 5.0;
/// Colours of the first arm, the second arm and all others.
const COLORS: [&str; 3] = ["#38759c", "#ac5022", "#13765b"];

/// The chart and the table of one study, from the rows of its runs.
///
/// # Errors
///
/// When the table is not the complete run this chart draws. The message names the first difference.
///
/// # Panics
///
/// On a table that lacks a column the study reads, or holds text where it
/// reads a number.
pub fn build(table: &Table, study: Study) -> Outcome {
    let grouped_rows = group_by(table.rows(), |r| {
        (r.int("width"), r.get("engine"), r.int("round"))
    });
    let runs = Index::new(grouped_rows.iter());
    let expected = study.widths().len() * BLOCK * cast::to_usize(ROUNDS);
    ensure(runs.len() == expected, || {
        format!("expected {expected} runs, found {}", runs.len())
    })?;
    let mut notes = String::new();
    let mut data: Vec<(String, [f64; 3])> = Vec::new();
    for &width in study.widths() {
        for engine in study.plans() {
            let mut summaries = Vec::new();
            let mut phases = Vec::new();
            let mut settled = Vec::new();
            let mut counted = Vec::new();
            for round in 1..=ROUNDS {
                let rows = runs.get(&(width, engine, round))?;
                let run = Run::read(rows, width)?;
                match study.report() {
                    Report::Phases => phases.push(run.phases()),
                    Report::Counters => {
                        settled.push(run.settled());
                        counted.push(counters(rows));
                    }
                    Report::Quantiles => {}
                }
                summaries.push(run.summary()?);
            }
            let [
                rate,
                write,
                write_tail,
                read,
                read_tail,
                read_far,
                batch,
                share,
            ] = across(&summaries);
            let label = format!("{width} / {engine}");
            let rates = || summaries.iter().map(|s| s[0]);
            write!(
                notes,
                "|{label}|{} ({}–{})|",
                grouped(rate, 0),
                grouped(smallest(rates()), 0),
                grouped(largest(rates()), 0)
            )
            .expect("write to a string");
            match study.report() {
                Report::Phases => {
                    let [first, second, later] = across(&phases);
                    writeln!(
                        notes,
                        "{read:.2}/{read_tail:.2}|{first:.1}|{second:.1}|{later:.1}|{batch:.1}|"
                    )
                }
                Report::Counters => {
                    let cells = if UNCOUNTED.contains(&engine) {
                        "—|—".to_owned()
                    } else {
                        let [hits, misses, used] = across(&counted);
                        format!("{hits:.0}/{misses:.0}|{used:.0}")
                    };
                    writeln!(
                        notes,
                        "{read:.2}/{read_tail:.2}|{:.2}|{batch:.1}|{cells}|",
                        median(settled)
                    )
                }
                Report::Quantiles => writeln!(
                    notes,
                    "{write:.1}/{write_tail:.1}|{read:.2}/{read_tail:.2}/{read_far:.2}|{batch:.1}|{share:.1}%|"
                ),
            }
            .expect("write to a string");
            data.push((label, [rate, write, batch]));
        }
    }
    let mut svg = Svg::new([
        format!(
            r#"<svg xmlns="http://www.w3.org/2000/svg" width="964" height="{}">"#,
            study.height()
        ),
        r#"<rect width="100%" height="100%" fill="white"/>"#.to_owned(),
        r##"<g font-family="sans-serif" font-size="14" fill="#16344c">"##.to_owned(),
        r#"<text x="16" y="25">Reads / engine</text><text x="160" y="25">Operations/s</text>"#.to_owned(),
        r#"<text x="425" y="25">Write median (µs)</text><text x="690" y="25">Read batch mean (µs)</text>"#.to_owned(),
    ]);
    let longest: [f64; 3] = std::array::from_fn(|j| largest(data.iter().map(|row| row.1[j])));
    for (i, (label, values)) in data.iter().enumerate() {
        let y = FIRST_ROW + i * ROW_STEP + (i / BLOCK) * BLOCK_GAP;
        svg.push(format!(
            r#"<text x="16" y="{}">{label}</text>"#,
            y + BASELINE
        ));
        let color = COLORS[(i % BLOCK).min(COLORS.len() - 1)];
        for ((x, value), longest) in COLUMNS.into_iter().zip(values).zip(longest) {
            let length = per(FULL * value, longest)?;
            svg.push(format!(
                r#"<rect x="{x}" y="{y}" width="{length:.1}" height="20" fill="{color}"/><text x="{:.1}" y="{}">{value:.0}</text>"#,
                x as f64 + length + VALUE_GAP,
                y + BASELINE
            ));
        }
    }
    Ok(Chart {
        svg: svg.finish("</g></svg>"),
        notes,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn studies_choose_arms_and_widths() {
        assert_eq!(
            Study::Engines.plans(),
            ["plain", "branch", "sqlite", "lmdb", "redb", "rocksdb"]
        );
        assert_eq!(Study::Skew.plans()[..2], ["plain", "move"]);
        assert_eq!(Study::Prime.plans()[..2], ["prime", "move"]);
        assert_eq!(Study::Inherit.plans()[..2], ["prime", "inherit"]);
        assert_eq!(
            Study::Mapping.plans()[..3],
            ["mapping", "inherit", "sqlite"]
        );
        assert_eq!(Study::Cache.widths(), [19, 99]);
        assert_eq!(
            (Study::Mapping.widths(), Study::Mapping.height()),
            (&[1, 19, 99][..], 730)
        );
        assert_eq!(Study::Reuse.height(), 500);
    }

    fn run(width: usize) -> Table {
        let mut text =
            String::from("step,write_ns,batch_ns,points_ns,setup_ns,drain_ns,hits,misses,bytes\n");
        for step in 1..=STEPS {
            let points = vec![(step * 1000).to_string(); width].join(" ");
            let counters = if step % 2 == 0 {
                format!("{step},1,{}", step * 10)
            } else {
                ",,".into()
            };
            writeln!(
                text,
                "{step},{},{},{points},500,1500,{counters}",
                step * 2000,
                step * 100
            )
            .expect("write to a string");
        }
        Table::parse(&text)
    }

    #[test]
    fn a_run_is_reduced_to_its_own_statistics() {
        let table = run(2);
        let rows: Vec<Row<'_>> = table.rows().collect();
        let seen = Run::read(&rows, 2).unwrap();
        let steps: i64 = (1..=128).sum();
        assert_eq!(seen.duration(), steps * 2100 + 2000);
        let summary = seen.summary().unwrap();
        assert_eq!(summary[0], 384e9 / seen.duration() as f64);
        // Nearest rank: the 64th and the 127th of 128 writes.
        assert_eq!((summary[1], summary[2]), (128.0, 254.0));
        // Of 256 reads: the 128th, the 254th and the 256th.
        assert_eq!((summary[3], summary[4], summary[5]), (64.0, 127.0, 128.0));
        assert_eq!(summary[6], steps as f64 * 100.0 / 128_000.0);
        assert_eq!(
            seen.phases()[0],
            (1..=32).sum::<i64>() as f64 * 100.0 / 32_000.0
        );
        assert_eq!(
            seen.phases()[2],
            (65..=128).sum::<i64>() as f64 * 100.0 / 64_000.0
        );
        assert_eq!(seen.settled(), 80.0);
        // Steps 64, 96 and 128.
        assert_eq!(counters(&rows), [288.0, 3.0, 1280.0]);
        assert!(Run::read(&rows, 3).is_err());
        assert!(Run::read(&rows[1..], 2).is_err());
        assert_eq!(across(&[[1.0, 9.0], [3.0, 5.0]]), [2.0, 7.0]);
        // A median of two counters can end in .5; it is printed like Python's
        // `:.0f`, which rounds an exact half to the even neighbour.
        let halves = [0.5, 1.5, 2.5].map(|x: f64| format!("{x:.0}"));
        assert_eq!(halves, ["0", "2", "2"]);
    }
}
