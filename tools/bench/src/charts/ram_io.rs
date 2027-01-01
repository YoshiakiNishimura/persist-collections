//! Two memory limits, or two key layouts, compared on the second pass of a
//! point-read trace whose keys changed since the first pass.
//!
//! Later experiments reused the file layout and added columns. The header
//! tells which experiment a file belongs to, and with it the plans, the last
//! two columns of the note and the heading.
use super::{
    Chart, Entry, Outcome, ensure,
    parts::{BYTES_PER_KIB, NS_PER_S, NS_PER_US, Span, has, longest, medians},
};
use crate::cast;
use crate::{
    pyfmt::grouped,
    stats::median,
    svg::Svg,
    table::{Row, Table},
};
use std::{collections::BTreeSet, fmt::Write};

pub const ENTRY: Entry = Entry {
    name: "ram-io",
    inputs: &["measurements/ram363.csv"],
    output: "measurements/ram363.svg",
    build: |tables| build(&tables[0]),
};

/// Archived pairs besides the one in `ENTRY`: chart name, CSV, SVG.
pub const ARCHIVED: &[[&str; 3]] = &[
    [
        "ram-io",
        "measurements/ram365.csv",
        "measurements/ram365.svg",
    ],
    [
        "ram-io",
        "measurements/ram366.csv",
        "measurements/ram366.svg",
    ],
    [
        "ram-io",
        "measurements/ram367.csv",
        "measurements/ram367.svg",
    ],
    [
        "ram-io",
        "measurements/ram368.csv",
        "measurements/ram368.svg",
    ],
    [
        "ram-io",
        "measurements/ram369.csv",
        "measurements/ram369.svg",
    ],
    [
        "ram-io",
        "measurements/ram370.csv",
        "measurements/ram370.svg",
    ],
    [
        "ram-io",
        "measurements/ram371.csv",
        "measurements/ram371.svg",
    ],
    [
        "ram-io",
        "measurements/ram372.csv",
        "measurements/ram372.svg",
    ],
    [
        "ram-io",
        "measurements/ram373.csv",
        "measurements/ram373.svg",
    ],
];

type Plans = [&'static str; 6];
const ENGINES: Plans = [
    "pread",
    "mapped",
    "lmdb-random",
    "redb",
    "sqlite",
    "rocksdb",
];
const CACHES: Plans = ["pread", "bypass", "lru8", "lru16", "lru32", "fifo32"];
const ADAPTIVE: Plans = ["pread", "bypass", "fifo32", "short", "medium", "long"];
const CHANGE: Plans = [
    "pread", "bypass", "fifo32", "medium", "repeat16", "repeat32",
];
const HANDOFF: Plans = [
    "repeat32",
    "trim",
    "reserve",
    "normal",
    "both",
    "reserveTrim",
];

const ROUNDS: i64 = 6;
/// Six plans, two arms, six rounds and two passes.
const ROWS: usize = 144;
const ARMS: usize = 2;
const PASSES: [&str; 2] = ["1", "2"];
/// The seed of the first pass; the second pass must use another.
const FIRST_SEED: &str = "17";
/// A limit in bytes is shown in MiB: shift by twenty bits.
const MIB_SHIFT: u32 = 20;
/// Bar colours of the first and the second arm.
const COLORS: [&str; ARMS] = ["#be5525", "#087768"];
/// Pixel width of the longest bar of a panel.
const BAR: f64 = 192.0;
/// Space between the end of a bar and its value.
const VALUE_GAP: f64 = 6.0;
/// Left edge of the first legend entry and of the first panel, and the
/// distance to the next one.
const LEGEND_X: usize = 650;
const LEGEND_STEP: usize = 160;
const PANEL_X: usize = 164;
const PANEL_STEP: usize = 285;
/// Top of the first plan's bars, the distance between plans and between the
/// two bars of a plan.
const FIRST_Y: usize = 101;
const ROW_STEP: usize = 63;
const ARM_STEP: usize = 22;
/// Text baselines below the top of a plan's row and of a bar.
const LABEL_BASELINE: usize = 26;
const VALUE_BASELINE: usize = 14;

/// The condition that the two bars of a plan compare.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Arm<'a> {
    /// Memory limit of the control group in bytes.
    Cap(i64),
    /// Layout of the keys: `clustered` or `scattered`.
    Layout(&'a str),
}

/// Which experiment the file belongs to, read from its header and plans.
#[expect(
    clippy::struct_excessive_bools,
    reason = "each field is an independent property read from the columns, not a state"
)]
struct Shape {
    /// A value cache reports hits, misses and bypasses.
    values: bool,
    /// The cache chooses its policy from the trace.
    auto: bool,
    /// Anonymous memory is recorded.
    handoff: bool,
    /// The policy decisions of each process are recorded.
    change: bool,
    /// The arms are key layouts under one limit.
    locality: bool,
    preloaded: bool,
}

/// What the second pass of one process contributes: lookups per second, the
/// 99% point in µs, KiB read per lookup and mean µs per lookup.
type Sample = [f64; 4];
const RATE: usize = 0;
const TAIL: usize = 1;
const IO: usize = 2;
const DELAY: usize = 3;

fn sample(row: &Row<'_>) -> Sample {
    let int = |column| row.int(column) as f64;
    [
        int("count") * NS_PER_S / int("read_ns"),
        int("p99_ns") / NS_PER_US,
        int("io_bytes") / BYTES_PER_KIB / int("count"),
        int("read_ns") / NS_PER_US / int("count"),
    ]
}

impl Shape {
    fn arm<'a>(&self, row: &Row<'a>) -> Arm<'a> {
        if self.locality {
            Arm::Layout(row.get("layout"))
        } else {
            Arm::Cap(row.int("cap_bytes"))
        }
    }
}

/// The decisions a plan records per process when the layout changes.
fn decisions(plan: &str) -> usize {
    match plan {
        "medium" => 2,
        "repeat16" => 8,
        "repeat32" => 4,
        _ => 0,
    }
}

/// An empty count is zero: plans without a cache leave the column blank.
fn count(row: &Row<'_>, column: &str) -> i64 {
    if row.get(column).is_empty() {
        0
    } else {
        row.int(column)
    }
}

fn distinct<'a, T: Ord>(
    rows: impl IntoIterator<Item = &'a Row<'a>>,
    of: impl Fn(&Row<'a>) -> T,
) -> usize {
    rows.into_iter().map(of).collect::<BTreeSet<T>>().len()
}

/// The chart of this experiment, from its archived table.
///
/// # Errors
///
/// When the table is not the complete run this chart draws. The message names the first difference.
pub fn build(table: &Table) -> Outcome {
    let rows: Vec<Row<'_>> = table.rows().collect();
    ensure(!rows.is_empty(), || "the table has no rows".to_owned())?;
    let any = |plan| rows.iter().any(|row| row.get("plan") == plan);
    let shape = Shape {
        values: has(table, "hits_both"),
        auto: any("medium"),
        handoff: has(table, "anon_kib"),
        change: has(table, "decisions"),
        locality: has(table, "layout"),
        preloaded: has(table, "preloaded_bytes"),
    };
    let mut plans = match (shape.values, shape.auto) {
        (_, true) => ADAPTIVE,
        (true, false) => CACHES,
        (false, false) => ENGINES,
    };
    if shape.change {
        plans = CHANGE;
        if any("sqlite") {
            plans = ENGINES;
            if !any("mapped") {
                plans[1] = "repeat32";
            }
        }
        if shape.handoff {
            plans = HANDOFF;
        }
        for row in &rows {
            let text = row.get("decisions");
            if shape.handoff {
                ensure(text.len() == 4 && row.int("anon_kib") > 0, || {
                    "a handoff process records four decisions and its memory".to_owned()
                })?;
            } else {
                ensure(text.len() == decisions(row.get("plan")), || {
                    format!("{} recorded decisions {text:?}", row.get("plan"))
                })?;
            }
            ensure(text.chars().all(|c| c == 'B' || c == 'F'), || {
                format!("unknown decision in {text:?}")
            })?;
        }
    }
    let caps: Vec<Arm<'_>> = rows
        .iter()
        .map(|row| shape.arm(row))
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    if shape.locality {
        ensure(
            caps == [Arm::Layout("clustered"), Arm::Layout("scattered")],
            || format!("unexpected layouts {caps:?}"),
        )?;
        ensure(distinct(&rows, |row| row.get("cap_bytes")) == 1, || {
            "layouts are compared under one limit".to_owned()
        })?;
    }
    ensure(caps.len() == ARMS && rows.len() == ROWS, || {
        format!(
            "expected {ARMS} arms and {ROWS} rows, found {} and {}",
            caps.len(),
            rows.len()
        )
    })?;
    ensure(
        rows.iter().all(|row| {
            row.int("count") > 0 && row.get("resident_before") == "0" && row.get("oom_kill") == "0"
        }),
        || "a process read nothing, started cached or was killed for memory".to_owned(),
    )?;
    ensure(distinct(&rows, |row| row.get("count")) == 1, || {
        "processes differ in their number of lookups".to_owned()
    })?;
    ensure(
        distinct(&rows, |row| row.get("second_seed")) == cast::to_usize(ROUNDS),
        || "every round needs its own second seed".to_owned(),
    )?;
    for round in 1..=ROUNDS {
        let group: Vec<Row<'_>> = rows
            .iter()
            .filter(|row| row.int("round") == round)
            .copied()
            .collect();
        for cap in &caps {
            let compared = group
                .iter()
                .filter(|row| !shape.change || shape.arm(row) == *cap);
            let traces = distinct(compared, |row| {
                [
                    "second_seed",
                    "unique_first",
                    "unique_second",
                    "shared_keys",
                ]
                .map(|column| row.get(column))
            });
            ensure(traces == 1, || {
                format!("round {round}: plans read {traces} different traces")
            })?;
        }
        ensure(
            group.iter().all(|row| {
                row.int("shared_keys") < row.int("unique_second")
                    && row.get("second_seed") != FIRST_SEED
            }),
            || format!("round {round}: the second pass must bring new keys"),
        )?;
        if shape.locality {
            ensure(
                distinct(&group, |row| [row.get("first_hot"), row.get("second_hot")]) == 1,
                || format!("round {round}: hot keys differ between plans"),
            )?;
            let digests: Vec<BTreeSet<&str>> = caps
                .iter()
                .map(|cap| {
                    group
                        .iter()
                        .filter(|row| shape.arm(row) == *cap)
                        .map(|row| row.get("trace_sha256"))
                        .collect()
                })
                .collect();
            ensure(
                digests.iter().all(|set| set.len() == 1) && digests[0] != digests[1],
                || format!("round {round}: each layout needs one trace of its own"),
            )?;
        }
        let seen: BTreeSet<_> = group
            .iter()
            .map(|row| (row.get("plan"), shape.arm(row), row.get("pass")))
            .collect();
        let wanted: BTreeSet<_> = plans
            .iter()
            .flat_map(|plan| {
                caps.iter()
                    .flat_map(move |cap| PASSES.iter().map(move |pass| (*plan, cap.clone(), *pass)))
            })
            .collect();
        ensure(seen == wanted, || {
            format!("round {round}: the matrix of plans, arms and passes is incomplete")
        })?;
    }

    let mut notes = String::new();
    let mut data: Vec<(&str, [Sample; ARMS])> = Vec::new();
    for plan in plans {
        // The second pass of every process of this plan, in file order.
        let second: Vec<Row<'_>> = rows
            .iter()
            .filter(|row| row.get("plan") == plan && row.get("pass") == PASSES[1])
            .copied()
            .collect();
        let of = |cap: &Arm<'_>| -> Vec<Row<'_>> {
            second
                .iter()
                .filter(|row| shape.arm(row) == *cap)
                .copied()
                .collect()
        };
        let samples: Vec<Vec<Sample>> = caps
            .iter()
            .map(|cap| {
                let mut group = of(cap);
                group.sort_by_key(|row| row.int("round"));
                group.iter().map(sample).collect()
            })
            .collect();
        let (low, high) = (&samples[0], &samples[1]);
        let (a, b) = (medians(low), medians(high));
        let gap = |column: usize| median(low.iter().zip(high).map(|(x, y)| x[column] - y[column]));
        let mut suffix = format!("{:+.2}|{:+.1}", gap(IO), gap(DELAY));
        // Each later experiment replaced these two columns with its own.
        let cached = || {
            ensure(shape.values, || {
                "this experiment needs the cache counters".to_owned()
            })
        };
        if shape.values {
            if second[0].get("hits_both").is_empty() {
                "—|—".clone_into(&mut suffix);
            } else {
                ensure(
                    second.iter().all(|row| {
                        row.int("hits_both") + row.int("misses_both") + row.int("bypasses_both")
                            == cast::to_i64(PASSES.len()) * row.int("count")
                    }),
                    || format!("{plan}: hits, misses and bypasses do not add up"),
                )?;
                let per = |cap: &Arm<'_>, of_row: fn(&Row<'_>) -> f64| {
                    median(
                        second
                            .iter()
                            .filter(|row| shape.arm(row) == *cap)
                            .map(of_row),
                    )
                };
                let ratio = |row: &Row<'_>| {
                    (100 * row.int("hits_both")) as f64
                        / (cast::to_i64(PASSES.len()) * row.int("count")) as f64
                };
                let evictions = |row: &Row<'_>| row.int("evictions_both") as f64;
                suffix = format!(
                    "{:.1}/{:.1}|{}/{}",
                    per(&caps[0], ratio),
                    per(&caps[1], ratio),
                    grouped(per(&caps[0], evictions), 0),
                    grouped(per(&caps[1], evictions), 0),
                );
            }
        }
        if shape.auto || shape.handoff {
            cached()?;
            let mut choices = [0; ARMS];
            let mut totals = [0.0; ARMS];
            for (slot, cap) in caps.iter().enumerate() {
                let runs = of(cap);
                choices[slot] = runs
                    .iter()
                    .filter(|row| {
                        if shape.change {
                            row.get("decisions").ends_with('F') || plan == "fifo32"
                        } else {
                            count(row, "hits_both") + count(row, "misses_both") > 0
                        }
                    })
                    .count();
                // Mean µs per lookup over both passes of each process.
                totals[slot] = median(runs.iter().flat_map(|row| {
                    rows.iter()
                        .filter(|start| {
                            start.get("pass") == PASSES[0]
                                && start.get("plan") == plan
                                && shape.arm(start) == *cap
                                && start.get("round") == row.get("round")
                        })
                        .map(|start| {
                            (row.int("read_ns") + start.int("read_ns")) as f64
                                / (cast::to_i64(PASSES.len())
                                    * row.int("count")
                                    * cast::whole_to_i64(NS_PER_US))
                                    as f64
                        })
                }));
            }
            suffix = format!(
                "{}/{}|{:.1}/{:.1}",
                choices[0], choices[1], totals[0], totals[1]
            );
        }
        if shape.handoff {
            let rss = |cap: &Arm<'_>| {
                median(
                    of(cap)
                        .iter()
                        .map(|row| row.int("anon_kib") as f64 / BYTES_PER_KIB),
                )
            };
            let kept = suffix.split('|').nth(1).unwrap_or_default().to_owned();
            suffix = format!("{:.1}/{:.1}|{kept}", rss(&caps[0]), rss(&caps[1]));
        }
        if shape.change && plans.contains(&"mapped") {
            cached()?;
            let reading =
                |cap: &Arm<'_>| of(cap).iter().filter(|row| row.int("io_bytes") > 0).count();
            suffix = format!("{}|{}", reading(&caps[0]), reading(&caps[1]));
        }
        let rate = |group: &[Sample]| {
            let rates: Vec<f64> = group.iter().map(|sample| sample[RATE]).collect();
            Span::of(&rates).round(|x| grouped(x, 0))
        };
        writeln!(
            notes,
            "|{plan}|{}|{}|{:.0} / {:.0}|{:.2} / {:.2}|{suffix}|",
            rate(low),
            rate(high),
            a[TAIL],
            b[TAIL],
            a[IO],
            b[IO],
        )
        .expect("write to a string");
        data.push((plan, [a, b]));
    }

    let limit = rows[0].int("cap_bytes") >> MIB_SHIFT;
    let mut heading = "Random point reads · new keys on pass 2".to_owned();
    if shape.locality {
        heading = format!("90/10 hot keys · {limit} MiB cap · pass 2");
    }
    if shape.values {
        let cache = if shape.auto {
            "Adaptive cache"
        } else {
            "Value cache"
        };
        heading = format!("{cache} · {heading}");
    }
    if shape.change {
        heading = format!("Locality change · {limit} MiB cap · pass 2");
    }
    if shape.preloaded {
        ensure(
            rows.iter().all(|row| {
                row.get("db_bytes") == row.get("preloaded_bytes") && row.int("max_events") == 0
            }),
            || "the preload must cover the file and stay under the limit".to_owned(),
        )?;
        heading = format!("Preloaded · {heading}");
    }
    let mut svg = Svg::new([
        r#"<svg xmlns="http://www.w3.org/2000/svg" width="1020" height="498" viewBox="0 0 1020 498">"#.to_owned(),
        r##"<rect width="100%" height="100%" fill="#f8fafc"/>"##.to_owned(),
        r##"<g font-family="sans-serif" font-size="14" fill="#17344f">"##.to_owned(),
        format!(r#"<text x="18" y="29" font-weight="bold" font-size="18">{heading}</text>"#),
        r#"<text x="18" y="53">WSL ext4 · 256 MiB logical values · 6 paired runs · medians</text>"#.to_owned(),
    ]);
    for (j, cap) in caps.iter().enumerate() {
        let x = LEGEND_X + j * LEGEND_STEP;
        let caption = match cap {
            Arm::Layout("clustered") if shape.change => "dense → sparse".to_owned(),
            _ if shape.change => "sparse → dense".to_owned(),
            Arm::Layout(layout) => (*layout).to_owned(),
            Arm::Cap(bytes) => format!("{} MiB cap", bytes >> MIB_SHIFT),
        };
        svg.push(format!(
            r#"<rect x="{x}" y="18" width="15" height="15" fill="{}"/><text x="{}" y="31">{caption}</text>"#,
            COLORS[j],
            x + 22
        ));
    }
    let panels = [
        (RATE, "Lookups/s ↑"),
        (TAIL, "p99 µs ↓"),
        (IO, "Linux KiB/lookup ↓"),
    ];
    for (j, (column, title)) in panels.into_iter().enumerate() {
        let x = PANEL_X + j * PANEL_STEP;
        svg.push(format!(
            r#"<text x="{x}" y="86" font-weight="bold">{title}</text>"#
        ));
        let scale = BAR
            / longest(
                data.iter()
                    .flat_map(|(_, arms)| arms.iter().map(|sample| sample[column])),
            )?;
        for (i, (name, arms)) in data.iter().enumerate() {
            let y = FIRST_Y + ROW_STEP * i;
            if j == 0 {
                svg.push(format!(
                    r#"<text x="18" y="{}">{name}</text>"#,
                    y + LABEL_BASELINE
                ));
            }
            for (m, sample) in arms.iter().enumerate() {
                let value = sample[column];
                let width = value * scale;
                let label = if column == IO {
                    format!("{value:.2}")
                } else {
                    grouped(value, 0)
                };
                svg.push(format!(
                    r#"<rect x="{x}" y="{}" width="{width:.1}" height="18" fill="{}"/><text x="{:.1}" y="{}">{label}</text>"#,
                    y + m * ARM_STEP,
                    COLORS[m],
                    x as f64 + width + VALUE_GAP,
                    y + VALUE_BASELINE + m * ARM_STEP,
                ));
            }
        }
    }
    svg.push(r#"<text x="18" y="486">Linux read_bytes measures guest I/O. Host cache and physical SSD traffic are not measured.</text>"#);
    Ok(Chart {
        svg: svg.finish("</g></svg>"),
        notes,
    })
}
