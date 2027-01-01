//! Read pressure of processes after the same whole-file preload, by plan and
//! by memory limit of the control group. Each cell is the median lookup rate;
//! its colour says whether the reads still reached the block layer.
use super::{
    Chart, Entry, Outcome, ensure,
    parts::{
        BYTES_PER_KIB, BYTES_PER_MIB, PHASE_HEADER, Passes, Span, has, lookup_us, phases, preloaded,
    },
};
use crate::cast;
use crate::{pyfmt::grouped, stats::median, svg::Svg, svg::px, table::Table};
use std::{collections::BTreeSet, fmt::Write};

/// One experiment that used this chart: its plans and its number of traces.
pub struct Variant {
    plans: &'static [&'static str],
    /// Traces per plan and limit: rounds times the two layouts.
    traces: usize,
    /// Whether the rows carry anonymous memory and the chart adds its column,
    /// the per-pass table and the height for eight plans.
    advice: bool,
}

/// Engines after a full preload.
const ENGINES_RUNS: Variant = Variant {
    plans: &[
        "pread",
        "mapped",
        "lmdb-random",
        "redb",
        "sqlite",
        "rocksdb",
    ],
    traces: 12,
    advice: false,
};
/// Mapped file against densely packed leaves.
const PACKING_RUNS: Variant = Variant {
    plans: &["mapped", "dense"],
    traces: 12,
    advice: false,
};
/// The same with leaf placement chosen from a sample.
const PLACEMENT_RUNS: Variant = Variant {
    plans: &["mapped", "dense", "auto-placement"],
    traces: 12,
    advice: false,
};
/// Kernel read-ahead advice on the dense plan, beside the engines.
const ADVICE_RUNS: Variant = Variant {
    plans: &[
        "dense",
        "normal",
        "positioned",
        "no-branch",
        "lmdb-random",
        "redb",
        "sqlite",
        "rocksdb",
    ],
    traces: 16,
    advice: true,
};
/// Advice on the file and on the mapping, crossed.
const CROSSED_RUNS: Variant = Variant {
    plans: &["dense", "file-normal", "map-normal", "normal"],
    traces: 24,
    advice: true,
};

pub const ENGINES: Entry = Entry {
    name: "preload-sweep",
    inputs: &["measurements/ram389.csv"],
    output: "measurements/ram389.svg",
    build: |tables| build(&tables[0], &ENGINES_RUNS),
};
pub const PACKING: Entry = Entry {
    name: "preload-sweep-packing",
    inputs: &["measurements/ram392.csv"],
    output: "measurements/ram392.svg",
    build: |tables| build(&tables[0], &PACKING_RUNS),
};
pub const PLACEMENT: Entry = Entry {
    name: "preload-sweep-placement",
    inputs: &["measurements/ram393.csv"],
    output: "measurements/ram393.svg",
    build: |tables| build(&tables[0], &PLACEMENT_RUNS),
};
pub const ADVICE: Entry = Entry {
    name: "preload-sweep-advice",
    inputs: &["measurements/ram397.csv"],
    output: "measurements/ram397.svg",
    build: |tables| build(&tables[0], &ADVICE_RUNS),
};
pub const CROSSED: Entry = Entry {
    name: "preload-sweep-crossed",
    inputs: &["measurements/ram398.csv"],
    output: "measurements/ram398.svg",
    build: |tables| build(&tables[0], &CROSSED_RUNS),
};

/// Archived pairs besides the ones in `ENTRIES`: chart name, CSV, SVG.
pub const ARCHIVED: &[[&str; 3]] = &[[
    "preload-sweep-placement",
    "measurements/ram394.csv",
    "measurements/ram394.svg",
]];

/// The limit whose passes the advice experiments tabulate, in MiB.
const DETAIL_CAP: i64 = 256;
/// A limit in bytes is shown in MiB: shift by twenty bits.
const MIB_SHIFT: u32 = 20;
const FIRST_Y: u32 = 100;
const ROW_STEP: u32 = 54;
/// Left edge of the first cell and the width shared by all cells.
const GRID_X: f64 = 148.0;
const GRID_WIDTH: f64 = 690.0;
/// Cells are narrower than their pitch, which leaves a gutter.
const CELL_WIDTH: f64 = 670.0;
/// Text starts this far inside a cell.
const INSET: f64 = 12.0;
/// The cell's top above the text baseline, and its height.
const CELL_RISE: u32 = 22;
const CELL_HEIGHT: u32 = 34;
/// Baseline of the limits written above the first row.
const CAP_Y: u32 = 62;
/// Colours of a cell with and without block reads.
const READS: &str = "#c85626";
const QUIET: &str = "#007467";
/// Document height and footer baseline for six plans and for eight.
const SIZES: [(u32, u32); 2] = [(430, 407), (540, 515)];

/// The chart of this experiment, from its archived table.
///
/// # Errors
///
/// When the table is not the complete run this chart draws. The message names the first difference.
pub fn build(table: &Table, variant: &Variant) -> Outcome {
    let runs = preloaded(table, |row| row.int("cap_bytes") >> MIB_SHIFT)?;
    let caps: BTreeSet<i64> = runs.trials.keys().map(|(_, cap, _)| *cap).collect();
    let expected = variant.plans.len() * caps.len() * variant.traces;
    ensure(
        runs.traces.len() == variant.traces && runs.trials.len() == expected,
        || {
            format!(
                "expected {} traces and {expected} processes, found {} and {}",
                variant.traces,
                runs.traces.len(),
                runs.trials.len()
            )
        },
    )?;
    ensure(!variant.advice || has(table, "anon_kib"), || {
        "this experiment records anonymous memory".to_owned()
    })?;
    let (height, footer) = SIZES[usize::from(variant.advice)];
    let mut svg = Svg::new([
        format!(
            r##"<svg xmlns="http://www.w3.org/2000/svg" width="850" height="{height}" font-family="sans-serif" fill="#17384c">"##
        ),
        r#"<rect width="100%" height="100%" fill="white"/>"#.to_owned(),
        r#"<text x="18" y="30">Median lookups/s after preload · cgroup limit (MiB)</text>"#
            .to_owned(),
    ]);
    let (extra, rule) = if variant.advice {
        ("匿名MiB|", "---:|")
    } else {
        ("", "")
    };
    let mut notes = format!(
        "|方式|DB MiB|上限 MiB|検索/s 中央 [最小–最大]|p99 µs|KiB/検索|上限到達試行|{extra}\n|---|---:|---:|---:|---:|---:|---:|{rule}\n"
    );
    let columns = caps.len() as f64;
    for (i, &plan) in variant.plans.iter().enumerate() {
        let y = FIRST_Y + cast::to_u32(i) * ROW_STEP;
        svg.push(format!(r#"<text x="15" y="{y}">{plan}</text>"#));
        for (j, cap) in caps.iter().enumerate() {
            let subset = runs.subset(plan, cap)?;
            let pairs = || subset.iter().map(|(_, pair)| pair);
            let first = |column| pairs().map(move |pair| pair.first.int(column));
            let rates: Vec<f64> = pairs().map(Passes::rate).collect();
            let span = Span::of(&rates);
            let io = median(pairs().map(Passes::io_kib));
            let rate = grouped(span.median, 0);
            let anonymous = if variant.advice {
                let mib = median(first("anon_kib").map(|kib| kib as f64 / BYTES_PER_KIB));
                format!("{mib:.2}|")
            } else {
                String::new()
            };
            writeln!(
                notes,
                "|{plan}|{:.1}|{cap}|{}|{:.1}|{io:.3}|{}/{}|{anonymous}",
                median(first("db_bytes").map(|bytes| bytes as f64 / BYTES_PER_MIB)),
                span.square(|x| grouped(x, 0)),
                median(pairs().flat_map(Passes::tails)),
                first("max_events").filter(|events| *events > 0).count(),
                variant.traces,
            )
            .expect("write to a string");
            let x = GRID_X + (j as f64 * GRID_WIDTH) / columns;
            if i == 0 {
                svg.push(format!(
                    r#"<text x="{}" y="{CAP_Y}">{cap} MiB</text>"#,
                    px(x + INSET)
                ));
            }
            let color = if io > 0.0 { READS } else { QUIET };
            svg.push(format!(
                r#"<rect x="{}" y="{}" width="{}" height="{CELL_HEIGHT}" fill="{color}"/><text x="{}" y="{y}" fill="white">{rate}</text>"#,
                px(x),
                y - CELL_RISE,
                px(CELL_WIDTH / columns),
                px(x + INSET),
            ));
        }
    }
    if variant.advice && caps.contains(&DETAIL_CAP) {
        writeln!(notes, "\n|256 MiB / 方式|{PHASE_HEADER}").expect("write to a string");
        for &plan in variant.plans {
            let cells = phases(&runs.subset(plan, &DETAIL_CAP)?, |rows| {
                let us = median(rows.iter().map(lookup_us));
                let kib = median(rows.iter().map(|row| {
                    row.int("io_bytes") as f64 / row.int("count") as f64 / BYTES_PER_KIB
                }));
                format!("{us:.1} / {kib:.2}")
            });
            writeln!(notes, "|{plan}|{}|", cells.join("|")).expect("write to a string");
        }
    }
    Ok(Chart {
        svg: svg.finish(&format!(
            r#"<text x="15" y="{footer}">Median guest read bytes per lookup: orange &gt; 0, green = 0</text></svg>"#
        )),
        notes,
    })
}
