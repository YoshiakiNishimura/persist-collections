//! Cold-start cost by engine and by the physical order in which the file is
//! warmed: forward from its start, or rotated to begin at a pivot. Trials are
//! matched by trace, so the two orders are compared pair by pair.
use super::{
    Chart, Entry, Outcome, ensure,
    parts::{
        BYTES_PER_MIB, BarRow, NS_PER_MS, PHASE_HEADER, Passes, Span, longest, lookup_us, phases,
        preloaded, saving,
    },
};
use crate::{
    pyfmt::{general, grouped},
    pyrandom::PyRandom,
    stats::median,
    svg::Svg,
    table::Table,
};
use std::fmt::Write;

pub const ENTRY: Entry = Entry {
    name: "preload-order",
    inputs: &["measurements/ram400.csv"],
    output: "measurements/ram400.svg",
    build: |tables| build(&tables[0]),
};

const PLANS: [&str; 5] = ["dense", "lmdb-random", "redb", "sqlite", "rocksdb"];
/// Warming orders and their bar colours. The first is the baseline.
const ORDERS: [(&str, &str); 2] = [("forward", "#617692"), ("rotate", "#00796d")];
/// Six rounds, each with a clustered and a scattered trace.
const TRACES: usize = 12;
/// Seed of the bootstrap interval in the archived note.
const SEED: u64 = 400;
/// Pixel width of the longest bar.
const BAR: f64 = 515.0;
const ROW: BarRow = BarRow {
    label_x: 15,
    bar_x: 227,
    value_x: 239,
    rise: 20,
    height: 25,
};
const FIRST_Y: u32 = 83;
const ROW_STEP: u32 = 46;
/// Extra space between engines.
const GROUP_GAP: u32 = 10;

/// Launch to exit of a process, reported on its first pass.
fn wall_ms(pair: &Passes<'_>) -> f64 {
    pair.first.int("wall_ns") as f64 / NS_PER_MS
}

/// The chart of this experiment, from its archived table.
///
/// # Errors
///
/// When the table is not the complete run this chart draws. The message names the first difference.
pub fn build(table: &Table) -> Outcome {
    for row in table.rows() {
        ensure(
            (row.int("pivot") > 0) == (row.get("order") == "rotate"),
            || "only a rotated preload has a pivot".to_owned(),
        )?;
    }
    let runs = preloaded(table, |row| row.get("order"))?;
    let expected = PLANS.len() * ORDERS.len() * TRACES;
    ensure(
        runs.traces.len() == TRACES && runs.trials.len() == expected,
        || {
            format!(
                "expected {TRACES} traces and {expected} processes, found {} and {}",
                runs.traces.len(),
                runs.trials.len()
            )
        },
    )?;
    let scale = BAR / longest(runs.trials.values().map(wall_ms))?;
    let mut rng = PyRandom::new(SEED);
    let mut svg = Svg::new([
        r##"<svg xmlns="http://www.w3.org/2000/svg" width="880" height="590" font-family="sans-serif" fill="#193449">"##,
        r#"<rect width="100%" height="100%" fill="white"/>"#,
        r#"<text x="18" y="35">Preload + residency check + process through verification and exit · median ms</text>"#,
    ]);
    let mut notes = String::from(
        "|方式 / 順序|DB MiB|総時間 ms [最小–最大]|準備 ms|検索/s|p99 µs|検索KiB/件|不在ページ 全 / 先頭|\n|---|---:|---:|---:|---:|---:|---:|---:|\n",
    );
    let (mut savings, mut passes) = (String::new(), String::new());
    let mut y = FIRST_Y;
    for plan in PLANS {
        let mut base = Vec::new();
        for (index, (order, color)) in ORDERS.into_iter().enumerate() {
            let subset = runs.subset(plan, &order)?;
            let pairs = || subset.iter().map(|(_, pair)| pair);
            let mid = |column| median(pairs().map(|pair| pair.first.int(column) as f64));
            let times: Vec<f64> = pairs().map(wall_ms).collect();
            let span = Span::of(&times);
            let label = format!("{plan} / {order}");
            writeln!(
                notes,
                "|{label}|{:.1}|{}|{:.1}|{}|{:.1}|{:.3}|{} / {}|",
                mid("db_bytes") / BYTES_PER_MIB,
                span.square(|x| format!("{x:.1}")),
                mid("prepare_ns") / NS_PER_MS,
                grouped(median(pairs().map(Passes::rate)), 0),
                median(pairs().flat_map(Passes::tails)),
                median(pairs().map(Passes::io_kib)),
                general(mid("missing")),
                general(mid("low_missing")),
            )
            .expect("write to a string");
            svg.push(ROW.line(
                y,
                &label,
                scale * span.median,
                color,
                &format!("{:.1}", span.median),
            ));
            y += ROW_STEP;
            if index == 0 {
                base = times;
            } else {
                let saved = saving(&mut rng, &base, &times);
                writeln!(
                    savings,
                    "|{plan}|{}/{}|{:+.1} [{:+.1}, {:+.1}]|",
                    saved.gains, saved.pairs, saved.median, saved.low, saved.high
                )
                .expect("write to a string");
            }
            let cells = phases(&subset, |rows| {
                format!("{:.1}", median(rows.iter().map(lookup_us)))
            });
            writeln!(passes, "|{label}|{}|", cells.join("|")).expect("write to a string");
        }
        y += GROUP_GAP;
    }
    write!(
        notes,
        "\n|方式|回転で短縮|短縮 ms 中央 [95%区間]|\n|---|---:|---:|\n{savings}\n|平均 µs/件|{PHASE_HEADER}\n{passes}"
    )
    .expect("write to a string");
    Ok(Chart {
        svg: svg.finish("</svg>"),
        notes,
    })
}
