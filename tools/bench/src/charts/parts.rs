//! Shapes that several charts share: summaries of repeated trials, the
//! interval of a paired difference, bar rows, and the table of preloaded
//! processes that answer one trace in two passes.
//!
//! Every function takes plain values and returns plain values. The order of
//! floating-point operations is part of each definition, because the archived
//! charts print coordinates with all their digits.
use super::ensure;
use crate::{
    pyrandom::PyRandom,
    stats::{median, nearest_rank, sorted},
    svg::px,
    table::{Row, Table},
};
use persist_collections::fold;
use std::collections::BTreeMap;

pub const NS_PER_S: f64 = 1e9;
pub const NS_PER_MS: f64 = 1e6;
pub const NS_PER_US: f64 = 1000.0;
pub const BYTES_PER_KIB: f64 = 1024.0;
pub const BYTES_PER_MIB: f64 = 1_048_576.0;

/// Whether the table has a column. Later experiments added columns to the
/// same file layout, so a chart reads the header to learn which one it has.
pub fn has(table: &Table, column: &str) -> bool {
    table.header.iter().any(|name| name == column)
}

/// The largest of `values`, which a chart divides by to scale its bars. It
/// must be positive: a chart without any length would divide by zero.
///
/// # Errors
///
/// When no value is above zero.
pub fn longest(values: impl IntoIterator<Item = f64>) -> Result<f64, String> {
    let longest = fold(values, f64::NEG_INFINITY, f64::max);
    ensure(longest > 0.0, || {
        format!("the longest bar must be positive, found {longest}")
    })?;
    Ok(longest)
}

/// The value at nearest rank `numerator / denominator` of unordered values.
///
/// # Errors
///
/// When there are no values.
pub fn quantile(
    values: impl IntoIterator<Item = f64>,
    numerator: usize,
    denominator: usize,
) -> Result<f64, String> {
    let ascending = sorted(values);
    ensure(!ascending.is_empty(), || {
        format!("no values for the {numerator}/{denominator} quantile")
    })?;
    Ok(nearest_rank(&ascending, numerator, denominator))
}

/// Median of each column of equally shaped trials.
pub fn medians<const N: usize>(trials: &[[f64; N]]) -> [f64; N] {
    std::array::from_fn(|column| median(trials.iter().map(|trial| trial[column])))
}

/// Median, smallest and largest of repeated trials.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Span {
    pub median: f64,
    pub least: f64,
    pub most: f64,
}

impl Span {
    pub fn of(values: &[f64]) -> Self {
        let (least, most) = fold(
            values.iter().copied(),
            (f64::INFINITY, f64::NEG_INFINITY),
            |(least, most), x| (least.min(x), most.max(x)),
        );
        Self {
            median: median(values.iter().copied()),
            least,
            most,
        }
    }

    fn wrapped(&self, text: impl Fn(f64) -> String, open: char, close: char) -> String {
        format!(
            "{} {open}{}–{}{close}",
            text(self.median),
            text(self.least),
            text(self.most)
        )
    }

    /// `median [least–most]`, each number written by `text`.
    pub fn square(&self, text: impl Fn(f64) -> String) -> String {
        self.wrapped(text, '[', ']')
    }

    /// `median (least–most)`.
    pub fn round(&self, text: impl Fn(f64) -> String) -> String {
        self.wrapped(text, '(', ')')
    }
}

/// Resamples drawn for the interval of a median difference. The archived
/// notes used ten thousand.
pub const RESAMPLES: usize = 10_000;
/// Positions of the 2.5% and 97.5% points among `RESAMPLES` ordered medians.
const INTERVAL: [usize; 2] = [249, 9749];

/// How much smaller the second of two paired series is.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Saving {
    /// Pairs in which the second value is smaller.
    pub gains: usize,
    pub pairs: usize,
    /// Median of `before - after`.
    pub median: f64,
    /// Bootstrap 95% interval of that median.
    pub low: f64,
    pub high: f64,
}

/// Compare paired series. The interval resamples the differences with
/// replacement, as many as there are pairs, and takes the median each time.
/// `rng` is advanced, so two comparisons from one generator are independent
/// and reproducible in their order.
pub fn saving(rng: &mut PyRandom, before: &[f64], after: &[f64]) -> Saving {
    let saved: Vec<f64> = before.iter().zip(after).map(|(a, b)| a - b).collect();
    let resampled = sorted((0..RESAMPLES).map(|_| median(rng.choices(&saved, saved.len()))));
    Saving {
        gains: saved.iter().filter(|d| **d > 0.0).count(),
        pairs: saved.len(),
        median: median(saved.iter().copied()),
        low: resampled[INTERVAL[0]],
        high: resampled[INTERVAL[1]],
    }
}

/// Geometry of a row that holds a label, a bar and the bar's value after its
/// end. `y` of a row is the text baseline.
#[derive(Clone, Copy, Debug)]
pub struct BarRow {
    pub label_x: u32,
    pub bar_x: u32,
    /// Where the value would start if the bar had no length.
    pub value_x: u32,
    /// Distance from the baseline up to the top of the bar.
    pub rise: u32,
    pub height: u32,
}

impl BarRow {
    pub fn line(&self, y: u32, label: &str, width: f64, color: &str, value: &str) -> String {
        format!(
            r#"<text x="{}" y="{y}">{label}</text><rect x="{}" y="{}" width="{}" height="{}" fill="{color}"/><text x="{}" y="{y}">{value}</text>"#,
            self.label_x,
            self.bar_x,
            y - self.rise,
            px(width),
            self.height,
            px(f64::from(self.value_x) + width),
        )
    }
}

/// Space between the end of a bar and the value printed after it.
const VALUE_GAP: f64 = 6.0;

/// A bar in a column that starts at `x`, with its value after its end on the
/// text baseline `baseline`.
pub fn column_bar(
    x: u32,
    y: u32,
    width: f64,
    height: u32,
    color: &str,
    baseline: u32,
    value: &str,
) -> String {
    format!(
        r#"<rect x="{x}" y="{y}" width="{}" height="{height}" fill="{color}"/><text x="{}" y="{baseline}">{value}</text>"#,
        px(width),
        px(f64::from(x) + width + VALUE_GAP),
    )
}

/// The round and the layout of a key sequence. Trials that share a trace
/// read the same keys in the same order.
pub type Trace<'a> = (&'a str, &'a str);

/// Where a trace starts: in the dense part of the key space or spread out.
pub const LAYOUTS: [&str; 2] = ["clustered", "scattered"];
/// A process answers its trace twice; the rows are told apart by this column.
const PASSES: [&str; 2] = ["1", "2"];

/// The two passes of one process.
#[derive(Clone, Copy)]
pub struct Passes<'a> {
    pub first: Row<'a>,
    pub second: Row<'a>,
}

impl<'a> Passes<'a> {
    pub fn both(&self) -> [Row<'a>; 2] {
        [self.first, self.second]
    }

    pub fn lookups(&self) -> i64 {
        self.first.int("count") + self.second.int("count")
    }

    /// Lookups per second over both passes.
    pub fn rate(&self) -> f64 {
        let read = self.first.int("read_ns") + self.second.int("read_ns");
        self.lookups() as f64 * NS_PER_S / read as f64
    }

    /// KiB read from the block layer per lookup over both passes.
    pub fn io_kib(&self) -> f64 {
        let bytes = self.first.int("io_bytes") + self.second.int("io_bytes");
        bytes as f64 / BYTES_PER_KIB / self.lookups() as f64
    }

    /// The 99th percentile of each pass in microseconds.
    pub fn tails(&self) -> [f64; 2] {
        self.both().map(|row| row.int("p99_ns") as f64 / NS_PER_US)
    }
}

/// Mean microseconds per lookup of one pass.
pub fn lookup_us(row: &Row<'_>) -> f64 {
    row.int("read_ns") as f64 / row.int("count") as f64 / NS_PER_US
}

/// Rows of an experiment that preloads the whole file and then reads.
pub struct Preloaded<'a, A> {
    /// Traces in the order of their first row.
    pub traces: Vec<Trace<'a>>,
    /// One process per plan, arm and trace.
    pub trials: BTreeMap<(&'a str, A, Trace<'a>), Passes<'a>>,
}

/// Pair the rows of a preload experiment. `arm` names the condition that is
/// compared besides the plan. The run is rejected unless the file was absent
/// from the cache before the preload, the preload covered the whole file, no
/// process was killed for memory, a trace has one digest in every trial, and
/// every process reported exactly its two passes.
///
/// # Errors
///
/// When a run breaks one of these conditions, or the traces of the plans and arms do not pair up.
/// The message names the first difference.
pub fn preloaded<'a, A: Ord + Clone>(
    table: &'a Table,
    arm: impl Fn(&Row<'a>) -> A,
) -> Result<Preloaded<'a, A>, String> {
    let mut digests: Vec<(Trace<'a>, &'a str)> = Vec::new();
    let mut halves: BTreeMap<(&'a str, A, Trace<'a>), [Option<Row<'a>>; 2]> = BTreeMap::new();
    for (index, row) in table.rows().enumerate() {
        let at = || format!("row {}", index + 1);
        ensure(
            row.get("resident_before") == "0" && row.get("oom_kill") == "0",
            || format!("{}: cached before the preload or killed for memory", at()),
        )?;
        ensure(row.get("db_bytes") == row.get("preloaded_bytes"), || {
            format!("{}: the preload did not cover the file", at())
        })?;
        let trace = (row.get("round"), row.get("layout"));
        let digest = row.get("trace_sha256");
        match digests.iter().find(|(seen, _)| *seen == trace) {
            Some((_, known)) => ensure(*known == digest, || {
                format!("{}: trace {trace:?} has two digests", at())
            })?,
            None => digests.push((trace, digest)),
        }
        let pass = PASSES.iter().position(|pass| *pass == row.get("pass"));
        let slot = pass.ok_or_else(|| format!("{}: pass {:?}", at(), row.get("pass")))?;
        let pair = halves
            .entry((row.get("plan"), arm(&row), trace))
            .or_default();
        ensure(pair[slot].is_none(), || {
            format!("{}: pass {} repeated", at(), PASSES[slot])
        })?;
        pair[slot] = Some(row);
    }
    let trials = halves
        .into_iter()
        .map(|(key, pair)| match pair {
            [Some(first), Some(second)] => Ok((key, Passes { first, second })),
            _ => Err(format!("{} on trace {:?} lacks a pass", key.0, key.2)),
        })
        .collect::<Result<_, _>>()?;
    Ok(Preloaded {
        traces: digests.into_iter().map(|(trace, _)| trace).collect(),
        trials,
    })
}

impl<'a, A: Ord + Clone> Preloaded<'a, A> {
    /// The process of every trace under one plan and arm, in trace order.
    ///
    /// # Errors
    ///
    /// When a trace has no trial under this plan and arm.
    pub fn subset(&self, plan: &'a str, arm: &A) -> Result<Vec<(Trace<'a>, Passes<'a>)>, String> {
        self.traces
            .iter()
            .map(|trace| {
                self.trials
                    .get(&(plan, arm.clone(), *trace))
                    .map(|pair| (*trace, *pair))
                    .ok_or_else(|| format!("no trial of {plan} on trace {trace:?}"))
            })
            .collect()
    }
}

/// Header of the table that `phases` fills, after its first cell.
pub const PHASE_HEADER: &str =
    "連続開始1周目|同2周目|分散開始1周目|同2周目|\n|---|---:|---:|---:|---:|";

/// Split processes by the layout their trace starts with and by pass, in the
/// order clustered first, clustered second, scattered first, scattered
/// second, and reduce each class to a cell of text.
pub fn phases<'a>(
    subset: &[(Trace<'a>, Passes<'a>)],
    cell: impl Fn(&[Row<'a>]) -> String,
) -> Vec<String> {
    LAYOUTS
        .iter()
        .flat_map(|layout| (0..PASSES.len()).map(move |pass| (layout, pass)))
        .map(|(layout, pass)| {
            let rows: Vec<Row<'a>> = subset
                .iter()
                .filter(|(trace, _)| trace.1 == *layout)
                .map(|(_, pair)| pair.both()[pass])
                .collect();
            cell(&rows)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn summaries_of_trials() {
        assert_eq!(longest([1.0, 4.0, 2.0]), Ok(4.0));
        assert!(longest([0.0, -1.0]).is_err());
        assert!(longest([]).is_err());
        let hundred = (1..=100).rev().map(f64::from);
        assert_eq!(quantile(hundred.clone(), 99, 100), Ok(99.0));
        assert_eq!(quantile(hundred, 999, 1000), Ok(100.0));
        assert!(quantile([], 99, 100).is_err());
        assert_eq!(medians(&[[1.0, 9.0], [3.0, 7.0], [2.0, 8.0]]), [2.0, 8.0]);
        let span = Span::of(&[1500.0, 2500.0, 1000.0, 4000.0]);
        assert_eq!(
            (span.median, span.least, span.most),
            (2000.0, 1000.0, 4000.0)
        );
        assert_eq!(span.square(|x| format!("{x:.1}")), "2000.0 [1000.0–4000.0]");
        assert_eq!(
            span.round(|x| crate::pyfmt::grouped(x, 0)),
            "2,000 (1,000–4,000)"
        );
    }

    // The expected numbers come from CPython 3.14:
    //   rng = random.Random(400); d = [a - b for a, b in zip(before, after)]
    //   boot = sorted(median(rng.choices(d, k=len(d))) for _ in range(10000))
    //   median(d), boot[249], boot[9749]
    // and the same again from the same generator with the series swapped.
    #[test]
    fn saving_matches_the_python_bootstrap() {
        let before = [10.5, 12.0, 9.25, 11.0, 10.0, 13.5, 9.0, 10.75];
        let after = [9.5, 12.5, 9.0, 8.0, 10.0, 11.25, 9.5, 10.0];
        let mut rng = PyRandom::new(400);
        let forward = saving(&mut rng, &before, &after);
        assert_eq!((forward.gains, forward.pairs), (5, 8));
        assert_eq!(
            (forward.median, forward.low, forward.high),
            (0.5, -0.5, 2.25)
        );
        let backward = saving(&mut rng, &after, &before);
        assert_eq!(backward.gains, 2);
        assert_eq!(
            (backward.median, backward.low, backward.high),
            (-0.5, -2.25, 0.5)
        );
    }

    #[test]
    fn bars_print_python_coordinates() {
        let row = BarRow {
            label_x: 16,
            bar_x: 145,
            value_x: 155,
            rise: 15,
            height: 18,
        };
        assert_eq!(
            row.line(60, "19 / lazy", 0.1 + 0.2, "#687895", "1.25"),
            r##"<text x="16" y="60">19 / lazy</text><rect x="145" y="45" width="0.30000000000000004" height="18" fill="#687895"/><text x="155.3" y="60">1.25</text>"##
        );
        assert_eq!(
            column_bar(210, 48, 177.0, 21, "#a54521", 65, "3.50"),
            r##"<rect x="210" y="48" width="177.0" height="21" fill="#a54521"/><text x="393.0" y="65">3.50</text>"##
        );
    }

    const HEADER: &str = "plan,round,layout,pass,count,read_ns,io_bytes,p99_ns,resident_before,oom_kill,db_bytes,preloaded_bytes,trace_sha256,cap";

    fn table(lines: &[&str]) -> Table {
        Table::parse(&format!("{HEADER}\n{}\n", lines.join("\n")))
    }

    #[test]
    fn pairs_the_passes_of_each_process() {
        let table = table(&[
            "dense,2,scattered,1,100,3000000,2048,9000,0,0,7,7,bb,64",
            "dense,1,clustered,2,100,1000000,0,5000,0,0,7,7,aa,64",
            "dense,2,scattered,2,100,1000000,2048,7000,0,0,7,7,bb,64",
            "dense,1,clustered,1,100,3000000,409600,8000,0,0,7,7,aa,64",
        ]);
        let runs = preloaded(&table, |row| row.int("cap")).unwrap();
        assert_eq!(runs.traces, [("2", "scattered"), ("1", "clustered")]);
        assert_eq!(runs.trials.len(), 2);
        let subset = runs.subset("dense", &64).unwrap();
        let pair = subset[1].1;
        assert_eq!(pair.first.get("read_ns"), "3000000");
        assert_eq!(pair.lookups(), 200);
        assert_eq!(pair.rate(), 50_000.0);
        assert_eq!(pair.io_kib(), 2.0);
        assert_eq!(pair.tails(), [8.0, 5.0]);
        assert_eq!(lookup_us(&pair.first), 30.0);
        assert!(runs.subset("sqlite", &64).is_err());
        assert!(runs.subset("dense", &128).is_err());
        let cells = phases(&subset, |rows| {
            rows.iter()
                .map(|row| row.get("read_ns"))
                .collect::<Vec<_>>()
                .join("+")
        });
        assert_eq!(cells, ["3000000", "1000000", "3000000", "1000000"]);
    }

    #[test]
    fn rejects_runs_that_break_the_method() {
        let good = "dense,1,clustered,1,100,3000000,0,8000,0,0,7,7,aa,64";
        let second = "dense,1,clustered,2,100,3000000,0,8000,0,0,7,7,aa,64";
        let arm = |row: &Row<'_>| row.int("cap");
        assert!(preloaded(&table(&[good, second]), arm).is_ok());
        for broken in [
            // Resident before the preload.
            "dense,1,clustered,2,100,3000000,0,8000,1,0,7,7,aa,64",
            // Killed for memory.
            "dense,1,clustered,2,100,3000000,0,8000,0,1,7,7,aa,64",
            // Preload shorter than the file.
            "dense,1,clustered,2,100,3000000,0,8000,0,0,7,6,aa,64",
            // Another digest for the same trace.
            "dense,1,clustered,2,100,3000000,0,8000,0,0,7,7,ab,64",
            // The first pass again.
            good,
            // A pass that the experiment does not have.
            "dense,1,clustered,3,100,3000000,0,8000,0,0,7,7,aa,64",
        ] {
            assert!(preloaded(&table(&[good, broken]), arm).is_err(), "{broken}");
        }
        // A process that reported one pass only.
        assert!(preloaded(&table(&[good]), arm).is_err());
    }
}
