//! Size estimates from a sample: signed error of the estimated size of the
//! boundary layout against the size actually built, per data distribution
//! and sampling method. Each line spans the 10th to the 90th percentile of
//! 24 rounds and the dot is the median.
//!
//! The actual sizes are used only to score the estimates after the fact.
use super::{Chart, Entry, Outcome, bars::per, ensure};
use crate::{
    stats::{median, median_int, sorted},
    svg::{Svg, px},
    table::{Row, Table},
};
use persist_collections::{group_by, sort_by};
use std::fmt::Write;

pub const ENTRY: Entry = Entry {
    name: "layout-sample",
    inputs: &["measurements/sample395.csv"],
    output: "measurements/sample395.svg",
    build: |tables| build(&tables[0]),
};

/// Further archived pairs this chart reproduces, relative to `tools/bench`.
pub const ARCHIVE: &[(&str, &str)] =
    &[("measurements/sample396.csv", "measurements/sample396.svg")];

/// Distribution and method pairs in one experiment.
const GROUPS: usize = 15;
const ROUNDS: i64 = 24;
/// Positions of the 10th and 90th percentile among 24 ascending errors.
const LOW: usize = 2;
const HIGH: usize = 21;
/// An estimate off by more than this many percent would have changed the
/// choice of layout.
const DECISIVE: f64 = 5.0;
const NS_PER_US: f64 = 1e3;

/// Line colour of each sampling method.
const METHODS: [(&str, &str); 5] = [
    ("stride", "#b34e25"),
    ("jitter", "#3173b2"),
    ("block", "#007963"),
    ("known", "#3173b2"),
    ("scan", "#b34e25"),
];

// Pixel geometry of the archived chart.
/// The x coordinate of zero error.
const ORIGIN: f64 = 455.0;
const PX_PER_PERCENT: f64 = 2.5;
const FIRST_ROW: i64 = 72;
const ROW_STEP: i64 = 36;
/// Text baseline below the centre line of a row.
const BASELINE: i64 = 5;
const TICKS: [i64; 5] = [-100, -50, 0, 50, 100];

fn position(percent: f64) -> String {
    px(ORIGIN + percent * PX_PER_PERCENT)
}

/// Ascending signed errors in percent of the estimate of one layout.
fn errors(rows: &[Row<'_>], layout: &str) -> Result<Vec<f64>, String> {
    let all = rows
        .iter()
        .map(|r| {
            let estimate = r.int(&format!("{layout}_est")) as f64;
            let actual = r.int(&format!("{layout}_actual")) as f64;
            Ok(100.0 * (per(estimate, actual)? - 1.0))
        })
        .collect::<Result<Vec<_>, String>>()?;
    Ok(sorted(all))
}

/// Classes in the order their first member appears in the table.
fn in_order_of_appearance<'a, K: Ord>(
    rows: impl IntoIterator<Item = Row<'a>>,
    key: impl Fn(&Row<'a>) -> K,
) -> Vec<(K, Vec<Row<'a>>)> {
    let numbered = group_by(rows.into_iter().enumerate(), |(_, row)| key(row));
    let classes = sort_by(numbered.into_groups(), |a, b| a.1[0].0.cmp(&b.1[0].0));
    classes
        .into_iter()
        .map(|(key, members)| (key, members.into_iter().map(|(_, row)| row).collect()))
        .collect()
}

/// The chart of this experiment, from its archived table.
///
/// # Errors
///
/// When the table is not the complete run this chart draws. The message names the first difference.
pub fn build(table: &Table) -> Outcome {
    let groups = in_order_of_appearance(table.rows(), |r| (r.get("case"), r.get("method")));
    ensure(groups.len() == GROUPS, || {
        format!("expected {GROUPS} groups, found {}", groups.len())
    })?;
    let mut svg = Svg::new([
        r##"<svg xmlns="http://www.w3.org/2000/svg" width="860" height="650" font-family="sans-serif" fill="#162f46">"##,
        r#"<rect width="100%" height="100%" fill="white"/>"#,
        r#"<text x="20" y="32">Boundary layout · signed error (%) · 10th to 90th percentile and median</text>"#,
    ]);
    let mut notes = String::from(
        "|分布 / 標本|密配置誤差 %|境界誤差 % 中央 [p10–p90]|過小推定で境界選択 / 過大推定で密配置|推定 µs|\n|---|---:|---:|---:|---:|\n",
    );
    let mut y = FIRST_ROW;
    for ((case, method), rows) in &groups {
        let rounds = sort_by(rows.iter().map(|r| r.int("round")), Ord::cmp);
        ensure(rounds.into_iter().eq(0..ROUNDS), || {
            format!(
                "{case} / {method} must have rounds 0 to {} once each",
                ROUNDS - 1
            )
        })?;
        let dense = median(errors(rows, "dense")?);
        let boundary = errors(rows, "boundary")?;
        let (low, mid, high) = (
            boundary[LOW],
            median(boundary.iter().copied()),
            boundary[HIGH],
        );
        let under = boundary.iter().filter(|x| **x <= -DECISIVE).count();
        let over = boundary.iter().filter(|x| **x > DECISIVE).count();
        let cost = median_int(rows.iter().map(|r| r.int("estimate_ns"))).f64() / NS_PER_US;
        writeln!(
            notes,
            "|{case} / {method}|{dense:+.1}|{mid:+.1} [{low:+.1}–{high:+.1}]|{under} / {over}|{cost:.0}|"
        )
        .expect("write to a string");
        let color = METHODS
            .iter()
            .find(|(name, _)| name == method)
            .ok_or_else(|| format!("no colour for method {method:?}"))?
            .1;
        svg.push(format!(
            r#"<text x="20" y="{}">{case} / {method}</text><line x1="{}" x2="{}" y1="{y}" y2="{y}" stroke="{color}" stroke-width="4"/><circle cx="{}" cy="{y}" r="6" fill="{color}"/><text x="760" y="{}">{mid:+.1}%</text>"#,
            y + BASELINE,
            position(low),
            position(high),
            position(mid),
            y + BASELINE,
        ));
        y += ROW_STEP;
    }
    for tick in TICKS {
        let x = position(tick as f64);
        svg.push(format!(
            r##"<path d="M{x} 47 V600" stroke="#153d5d" opacity=".26"/><text x="{x}" y="630" text-anchor="middle">{tick}</text>"##
        ));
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
    fn groups_keep_the_order_of_the_table() {
        let table = Table::parse("case,round\nzipf,0\nflat,0\nzipf,1\n");
        let groups = in_order_of_appearance(table.rows(), |r| r.get("case"));
        let shape: Vec<(&str, Vec<i64>)> = groups
            .iter()
            .map(|(case, rows)| (*case, rows.iter().map(|r| r.int("round")).collect()))
            .collect();
        assert_eq!(shape, [("zipf", vec![0, 1]), ("flat", vec![0])]);
    }

    #[test]
    fn errors_are_signed_percentages_in_ascending_order() {
        let table = Table::parse("dense_est,dense_actual\n150,100\n50,100\n100,100\n");
        let rows: Vec<Row<'_>> = table.rows().collect();
        assert_eq!(errors(&rows, "dense").unwrap(), [-50.0, 0.0, 50.0]);
        assert_eq!(position(-50.0), "330.0");
        let zero = Table::parse("dense_est,dense_actual\n1,0\n");
        assert!(errors(&zero.rows().collect::<Vec<_>>(), "dense").is_err());
    }
}
