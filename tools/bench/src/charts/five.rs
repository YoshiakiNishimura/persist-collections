//! Engine comparisons on one trace: four panels, one bar per engine. A bar
//! is the median of the runs and the line over it spans minimum to maximum.
//! Engines are ordered by median inside each panel, and each panel has its
//! own scale.
//!
//! One function draws five experiments. The columns of the CSV say which one
//! it is, and each experiment fixes the panel titles, the measured column,
//! the arm drawn in each panel and the captions.
use super::{Chart, Entry, Outcome, bars::per, ensure};
use crate::cast;
use crate::{
    pyfmt::grouped,
    stats::{largest, median, smallest},
    svg::{Svg, px},
    table::Table,
};
use persist_collections::sort_by;

pub const ENTRY: Entry = Entry {
    name: "five",
    inputs: &["measurements/five265.csv"],
    output: "measurements/five265.svg",
    build: |tables| build(&tables[0]),
};

/// Further archived pairs this chart reproduces, relative to `tools/bench`.
/// Listed here so the archive test covers each experiment the chart draws.
pub const ARCHIVE: &[(&str, &str)] = &[
    (
        "measurements/five265-base.csv",
        "measurements/five265-base.svg",
    ),
    ("measurements/insert286.csv", "measurements/insert286.svg"),
    ("measurements/cold278.csv", "measurements/cold278.svg"),
    ("measurements/cold285.csv", "measurements/cold285.svg"),
    ("measurements/mixed269.csv", "measurements/mixed269.svg"),
    ("measurements/range267.csv", "measurements/range267.svg"),
];

/// Engine keys in the CSV and the names drawn, in the order ties keep.
const ENGINES: [(&str, &str); 5] = [
    ("pc", "persist COW"),
    ("redb", "redb"),
    ("rocksdb", "RocksDB"),
    ("sqlite", "SQLite"),
    ("lmdb", "LMDB"),
];
/// A run that contains this engine compares the page-budget variant instead
/// of the default one: `pc` is dropped and this engine is listed last.
const BUDGET: (&str, &str) = ("budget", "COW (page)");
/// Engines of this library, drawn in the accent colour.
const OURS: [&str; 2] = ["pc", "budget"];
const ACCENT: &str = "#10a78d";
const OTHER: &str = "#76a1cd";

/// Unit conversions of the measured columns.
const BYTES_PER_MIB: f64 = 1_048_576.0;
const NS_PER_US: f64 = 1e3;
/// Nanoseconds per millisecond; also bytes per megabyte for the `bytes` column.
const PER_MILLION: f64 = 1e6;

/// Runs per engine and arm: the range-scan experiment ran ten, the others five.
const SCAN_RUNS: usize = 10;
const RUNS: usize = 5;

// Pixel geometry of the archived charts: a 2 × 2 grid of panels.
const PANEL_LEFT: i64 = 25;
const PANEL_TOP: i64 = 98;
const PANEL_STEP_X: i64 = 535;
const PANEL_STEP_Y: i64 = 300;
const PANELS_PER_ROW: usize = 2;
/// Offsets inside a panel.
const INSET: i64 = 18;
const TITLE_DROP: i64 = 32;
const FIRST_ROW: i64 = 67;
const ROW_STEP: i64 = 44;
const BAR_LEFT: i64 = 117;
const VALUE_LEFT: i64 = 429;
/// Text baseline below the centre line of a row.
const BASELINE: i64 = 5;
/// Half the bar height: the bar is centred on the row.
const HALF_BAR: i64 = 10;
/// Length of the longest line in a panel.
const FULL: f64 = 300.0;

struct Panel {
    title: &'static str,
    /// The measured column.
    field: &'static str,
    /// The value of the arm column that selects this panel's rows.
    arm: &'static str,
}

const fn panel(title: &'static str, field: &'static str, arm: &'static str) -> Panel {
    Panel { title, field, arm }
}

const ADJACENT: [Panel; 4] = [
    panel("1,024 new keys  /  total ms", "update_ns", "insert"),
    panel("1,024 overwrites  /  total ms", "update_ns", "overwrite"),
    panel("New keys  /  p99 ms", "commit99_ns", "insert"),
    panel("Overwrites  /  p99 ms", "commit99_ns", "overwrite"),
];
const COLD: [Panel; 4] = [
    panel("Cold  /  total ms", "total_ns", "cold"),
    panel("Repeat  /  total ms", "total_ns", "repeat"),
    panel("Cold  /  p99 µs", "p99_ns", "cold"),
    panel("Cold  /  process read MiB", "read_bytes", "cold"),
];
const MIXED: [Panel; 4] = [
    panel("1,024 cycles  /  total ms", "wall_ns", "9"),
    panel("Synchronous writes  /  total ms", "write_ns", "9"),
    panel("Open + close read views  /  total ms", "view_ns", "9"),
    panel("9,216 point reads  /  total ms", "probe_ns", "9"),
];
const SCAN: [Panel; 4] = [
    panel("100 ranges of 1,000 rows  /  ms", "scan_ns", "0"),
    panel("Range p50  /  µs", "p50_ns", "0"),
    panel("Range p99  /  µs", "p99_ns", "0"),
    panel("Logical file sizes  /  MB", "bytes", "0"),
];
const LOAD: [Panel; 4] = [
    panel("Ordered load  /  100k rows", "load_ns", "1"),
    panel("Point lookups  /  10k keys", "get_ns", "1"),
    panel("1,024 updates  /  1 per commit", "update_ns", "1"),
    panel("1,024 updates  /  128 per commit", "update_ns", "128"),
];

/// Which experiment a table holds, read from its columns. The tests are
/// independent because the captions consult them in different orders.
#[expect(
    clippy::struct_excessive_bools,
    reason = "each field is an independent property read from the columns, not a state"
)]
#[derive(Clone, Copy, Debug, PartialEq)]
struct Shape {
    /// Upserts of absent and existing neighbouring keys.
    adjacent: bool,
    /// Cold and repeated point reads.
    cold: bool,
    /// Write, view and probe cycles.
    mixed: bool,
    /// Range scans.
    scan: bool,
}

impl Shape {
    fn of(header: &[String]) -> Self {
        let has = |column: &str| header.iter().any(|name| name == column);
        Self {
            adjacent: has("mode") && has("commit99_ns"),
            cold: has("read_bytes"),
            mixed: has("wall_ns"),
            scan: has("scan_ns"),
        }
    }

    fn title(self) -> &'static str {
        if self.adjacent {
            "Durable upserts   /   adjacent absent vs existing keys"
        } else if self.cold {
            "Random points   /   262,144 keys × 1 KiB"
        } else {
            "Durable ordered maps   /   100,000 integer pairs"
        }
    }

    fn subtitle(self) -> &'static str {
        if self.cold {
            "WSL ext4     •     2,048 lookups     •     5 runs     •     line = min to max"
        } else if self.scan {
            "WSL ext4     •     single client     •     10 runs     •     lower is better     •     line = min to max"
        } else {
            "WSL ext4     •     single client     •     5 runs     •     elapsed ms, lower is better     •     line = min to max"
        }
    }

    fn panels(self) -> &'static [Panel; 4] {
        if self.adjacent {
            &ADJACENT
        } else if self.cold {
            &COLD
        } else if self.mixed {
            &MIXED
        } else if self.scan {
            &SCAN
        } else {
            &LOAD
        }
    }

    /// The column whose value selects the rows of a panel.
    fn arm_column(self) -> &'static str {
        if self.adjacent {
            "mode"
        } else if self.cold {
            "pass"
        } else {
            "width"
        }
    }

    fn runs(self) -> usize {
        if self.scan { SCAN_RUNS } else { RUNS }
    }

    fn footer(self) -> &'static str {
        if self.adjacent {
            "100,000 preloaded even keys. One commit per put. Fresh database per run. Reopen and verify all expected values."
        } else if self.cold {
            "Per-file Linux cache eviction before open. Host cache may remain warm. Every value verified."
        } else if self.mixed {
            "Independent scales. One durable update then nine checked reads per cycle. All 100k keys checked on reopen."
        } else if self.scan {
            "Independent scales. Warm scans, reusable output vector. All keys and values checked outside timing."
        } else {
            "Independent scales. Load and lookup use the single-update runs. Clean reopen verifies all 100k keys outside timing."
        }
    }
}

/// The divisor that turns a measured column into the unit its panel names.
fn unit(field: &str) -> f64 {
    match field {
        "read_bytes" => BYTES_PER_MIB,
        "p50_ns" | "p99_ns" => NS_PER_US,
        _ => PER_MILLION,
    }
}

/// The engines drawn, given the engine keys present in the table.
fn engines<'a>(present: impl IntoIterator<Item = &'a str>) -> Vec<(&'static str, &'static str)> {
    if present.into_iter().any(|engine| engine == BUDGET.0) {
        let mut names = ENGINES[1..].to_vec();
        names.push(BUDGET);
        names
    } else {
        ENGINES.to_vec()
    }
}

fn label(x: i64, y: i64, text: &str, size: u32, weight: u32) -> String {
    format!(r#"<text x="{x}" y="{y}" font-size="{size}" font-weight="{weight}">{text}</text>"#)
}

const TEXT: u32 = 14;
const REGULAR: u32 = 400;
const SEMIBOLD: u32 = 600;
const BOLD: u32 = 700;

/// The chart of this experiment, from its archived table.
///
/// # Errors
///
/// When the table is not the complete run this chart draws. The message names the first difference.
pub fn build(table: &Table) -> Outcome {
    ensure(!table.rows.is_empty(), || "the table has no rows".into())?;
    let shape = Shape::of(&table.header);
    let names = engines(table.rows().map(|r| r.get("engine")));
    let mut svg = Svg::new([
        r#"<svg xmlns="http://www.w3.org/2000/svg" width="1100" height="742" viewBox="0 0 1100 742">"#,
        r##"<rect width="1100" height="742" rx="16" fill="#f4f7fb"/>"##,
        r##"<g font-family="sans-serif" fill="#142d41">"##,
    ]);
    svg.push(label(36, 44, shape.title(), 25, BOLD));
    svg.push(label(36, 72, shape.subtitle(), TEXT, REGULAR));
    for (j, panel) in shape.panels().iter().enumerate() {
        let x = PANEL_LEFT + cast::to_i64(j % PANELS_PER_ROW) * PANEL_STEP_X;
        let y = PANEL_TOP + cast::to_i64(j / PANELS_PER_ROW) * PANEL_STEP_Y;
        svg.push(format!(
            r#"<rect x="{x}" y="{y}" width="515" height="282" rx="12" fill="white"/>"#
        ));
        svg.push(label(x + INSET, y + TITLE_DROP, panel.title, 18, BOLD));
        let divisor = unit(panel.field);
        let series: Vec<(&str, &str, Vec<f64>)> = names
            .iter()
            .map(|&(engine, name)| {
                let values = table
                    .rows()
                    .filter(|r| r.get("engine") == engine && r.get(shape.arm_column()) == panel.arm)
                    .map(|r| r.int(panel.field) as f64 / divisor)
                    .collect();
                (engine, name, values)
            })
            .collect();
        for (engine, _, values) in &series {
            ensure(values.len() == shape.runs(), || {
                format!(
                    "{engine} has {} runs of {} in arm {}, expected {}",
                    values.len(),
                    panel.field,
                    panel.arm,
                    shape.runs()
                )
            })?;
        }
        let top = largest(series.iter().flat_map(|s| s.2.iter().copied()));
        let scale = per(FULL, top)?;
        let ranked = sort_by(
            series
                .iter()
                .map(|(e, n, v)| (*e, *n, v, median(v.iter().copied()))),
            |a, b| a.3.total_cmp(&b.3),
        );
        for (i, (engine, name, values, mid)) in ranked.into_iter().enumerate() {
            let cy = y + FIRST_ROW + cast::to_i64(i) * ROW_STEP;
            svg.push(label(x + INSET, cy + BASELINE, name, TEXT, REGULAR));
            let start = x + BAR_LEFT;
            let color = if OURS.contains(&engine) {
                ACCENT
            } else {
                OTHER
            };
            svg.push(format!(
                r#"<rect x="{start}" y="{}" width="{}" height="20" fill="{color}" rx="3"/>"#,
                cy - HALF_BAR,
                px(mid * scale)
            ));
            svg.push(format!(
                r##"<path d="M{} {cy}H{}" stroke="#142d41" stroke-width="2"/>"##,
                px(start as f64 + smallest(values.iter().copied()) * scale),
                px(start as f64 + largest(values.iter().copied()) * scale),
            ));
            svg.push(label(
                x + VALUE_LEFT,
                cy + BASELINE,
                &grouped(mid, 2),
                TEXT,
                SEMIBOLD,
            ));
        }
    }
    svg.push(label(36, 722, shape.footer(), TEXT, REGULAR));
    Ok(Chart {
        svg: svg.finish("</g></svg>"),
        notes: String::new(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fmt::Write as _;

    fn shape(header: &str) -> Shape {
        Shape::of(&header.split(',').map(str::to_owned).collect::<Vec<_>>())
    }

    #[test]
    fn columns_select_the_experiment() {
        let cold = shape("engine,pass,total_ns,p99_ns,read_bytes");
        assert!(cold.cold && !cold.adjacent);
        assert_eq!((cold.arm_column(), cold.runs()), ("pass", RUNS));
        assert_eq!(cold.panels()[3].field, "read_bytes");
        let scan = shape("engine,width,scan_ns,p50_ns,p99_ns,bytes");
        assert_eq!((scan.arm_column(), scan.runs()), ("width", SCAN_RUNS));
        // `mode` alone does not make an upsert table.
        assert!(!shape("engine,mode,update_ns").adjacent);
        assert_eq!(shape("engine,mode,commit99_ns").arm_column(), "mode");
        assert_eq!(shape("engine,width,load_ns").panels()[0].field, "load_ns");
    }

    #[test]
    fn units_and_engine_lists() {
        assert_eq!(unit("read_bytes"), 1_048_576.0);
        assert_eq!(unit("p99_ns"), 1e3);
        assert_eq!(unit("bytes"), 1e6);
        assert_eq!(engines(["pc", "redb"])[0].0, "pc");
        let budget = engines(["redb", "budget"]);
        assert_eq!(budget.len(), 5);
        assert_eq!((budget[0].0, budget[4]), ("redb", BUDGET));
    }

    #[test]
    fn ties_keep_engine_order_and_bars_scale_to_the_longest_line() {
        let mut text = String::from("engine,width,load_ns,get_ns,update_ns\n");
        for engine in ["pc", "redb", "rocksdb", "sqlite", "lmdb"] {
            for width in ["1", "128"] {
                for run in 0..5 {
                    let ns = if engine == "lmdb" {
                        1_000_000
                    } else {
                        2_000_000 + run * 1_000_000
                    };
                    writeln!(text, "{engine},{width},{ns},{ns},{ns}").expect("write to a string");
                }
            }
        }
        let chart = build(&Table::parse(&text)).unwrap();
        let names: Vec<&str> = chart
            .svg
            .lines()
            .filter(|line| line.contains(r#"font-size="14" font-weight="400""#))
            .take(6)
            .map(|line| line.split(['>', '<']).nth(2).unwrap())
            .collect();
        assert_eq!(
            names[1..],
            ["LMDB", "persist COW", "redb", "RocksDB", "SQLite"]
        );
        assert!(chart.svg.contains(r#"H442.0" stroke"#));
        assert!(chart.svg.contains(">4.00</text>"));
        assert!(build(&Table::parse("engine,width,load_ns\npc,1,5\n")).is_err());
    }
}
