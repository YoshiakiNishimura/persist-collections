//! Where a slow cache miss spends its time: mean time of the slowest decile
//! of misses, split into reading, decoding and routing, admission and the
//! rest, per read width, writer age and cache policy.
//!
//! The miss table has one row per missed read. It must hold exactly the reads
//! that the class table marks as misses.
use super::{Chart, Entry, Outcome, bars::per, ensure};
use crate::cast;
use crate::{
    pyfmt::Num,
    stats::{largest, mean_int, sum_compensated},
    svg::Svg,
    table::{Row, Table},
};
use persist_collections::{group_by, sort_by};
use std::{collections::BTreeSet, fmt::Write};

pub const ENTRY: Entry = Entry {
    name: "misses",
    inputs: &["measurements/misses386.csv", "measurements/classes385.csv"],
    output: "measurements/misses386.svg",
    build: |tables| build(&tables[0], &tables[1]),
};

/// The columns that identify one read in the miss table.
const READ: [&str; 6] = ["round", "width", "plan", "epoch", "age", "point"];
/// The class letter of a cache miss.
const MISS: char = 'M';
const WIDTHS: [&str; 2] = ["19", "99"];
const PLANS: [&str; 2] = ["fresh", "retag"];
/// A writer age up to this many batches counts as early.
const EARLY_AGES: i64 = 4;
/// The slow tail is the last tenth of the misses ordered by total time.
const TAIL: (usize, usize) = (9, 10);
/// Timed phases of a miss; the total also covers time outside them.
const PHASES: [&str; 3] = ["load", "route", "admit"];
const NS_PER_US: f64 = 1e3;

// Pixel geometry of the archived chart.
const SEGMENT_COLORS: [&str; 4] = ["#27628a", "#b95724", "#077768", "#99a1ac"];
const SEGMENT_NAMES: [&str; 4] = ["Read", "Decode + route", "Admission", "Other"];
const LEGEND_STEP: usize = 155;
const BAR_LEFT: i64 = 210;
/// Length of the longest stacked bar.
const FULL: f64 = 580.0;
const FIRST_ROW: usize = 72;
const ROW_STEP: usize = 46;
/// Text baseline below the top of a bar.
const BASELINE: usize = 17;
/// Space between the end of a bar and its total.
const VALUE_GAP: f64 = 7.0;

/// The reads the class table marks as misses, as text keys of the miss table.
fn marked(classes: &Table) -> BTreeSet<[String; 6]> {
    classes
        .rows()
        .flat_map(|r| {
            // Points are numbered from one in the miss table.
            r.get("classes")
                .chars()
                .enumerate()
                .filter(|(_, class)| *class == MISS)
                .map(move |(i, _)| {
                    let own = |column: &str| r.get(column).to_owned();
                    [
                        own("round"),
                        own("width"),
                        own("plan"),
                        own("epoch"),
                        own("age"),
                        (i + 1).to_string(),
                    ]
                })
        })
        .collect()
}

/// Check that the miss rows are exactly the marked reads, each once.
fn matched(misses: &Table, classes: &Table) -> Result<(), String> {
    let mut expected = marked(classes);
    ensure(expected.len() == misses.rows.len(), || {
        format!(
            "{} reads are marked as misses but {} are profiled",
            expected.len(),
            misses.rows.len()
        )
    })?;
    for row in misses.rows() {
        let key = READ.map(|column| row.get(column).to_owned());
        ensure(expected.remove(&key), || {
            format!("read {key:?} is profiled twice or is not marked as a miss")
        })?;
    }
    Ok(())
}

/// Mean µs of each phase over the slow tail, then the remainder of the total.
struct Tail {
    size: usize,
    of: usize,
    phases: [f64; 3],
    total: f64,
}

impl Tail {
    fn segments(&self) -> [f64; 4] {
        let [load, route, admit] = self.phases;
        [load, route, admit, self.total - load - route - admit]
    }
}

fn tail(group: &[Row<'_>]) -> Result<Tail, String> {
    let ordered = sort_by(group.iter().copied(), |a, b| {
        a.int("total_ns").cmp(&b.int("total_ns"))
    });
    let slow = &ordered[ordered.len() * TAIL.0 / TAIL.1..];
    ensure(!slow.is_empty(), || "a group has no misses".into())?;
    let mean =
        |phase: &str| mean_int(slow.iter().map(|r| r.int(&format!("{phase}_ns")))) / NS_PER_US;
    Ok(Tail {
        size: slow.len(),
        of: ordered.len(),
        phases: PHASES.map(mean),
        total: mean("total"),
    })
}

/// The chart of this experiment, from its archived tables.
///
/// # Errors
///
/// When the table is not the complete run this chart draws. The message names the first difference.
pub fn build(misses: &Table, classes: &Table) -> Outcome {
    matched(misses, classes)?;
    let groups = group_by(misses.rows(), |r| {
        (r.get("width"), r.int("age") <= EARLY_AGES, r.get("plan"))
    });
    let mut notes = String::new();
    let mut data = Vec::new();
    for width in WIDTHS {
        for early in [true, false] {
            for plan in PLANS {
                let group = groups
                    .iter()
                    .find(|(key, _)| **key == (width, early, plan))
                    .map_or(&[][..], |(_, rows)| rows);
                let seen = tail(group)?;
                let age = if early { "first4" } else { "later" };
                let name = format!("{width} / {age} / {plan}");
                let [load, route, admit] = seen.phases;
                writeln!(
                    notes,
                    "|{name}|{}/{}|{load:.2}|{route:.2}|{admit:.2}|{:.2}|",
                    seen.size, seen.of, seen.total
                )
                .expect("write to a string");
                data.push((name, seen.segments()));
            }
        }
    }
    let mut svg = Svg::new([
        r#"<svg xmlns="http://www.w3.org/2000/svg" width="910" height="450">"#,
        r##"<rect width="100%" height="100%" fill="#f7fafc"/>"##,
        r##"<g font-family="sans-serif" font-size="14" fill="#16344c">"##,
        r#"<text x="16" y="26">Slowest decile of misses · mean time per lookup (µs)</text>"#,
    ]);
    for (j, (label, color)) in SEGMENT_NAMES.into_iter().zip(SEGMENT_COLORS).enumerate() {
        svg.push(format!(
            r#"<text x="{}" y="54" fill="{color}">{label}</text>"#,
            cast::to_usize(BAR_LEFT) + j * LEGEND_STEP
        ));
    }
    let scale = per(
        FULL,
        largest(data.iter().map(|(_, segments)| sum_compensated(*segments))),
    )?;
    for (i, (name, segments)) in data.iter().enumerate() {
        let y = FIRST_ROW + i * ROW_STEP;
        svg.push(format!(
            r#"<text x="16" y="{}">{name}</text>"#,
            y + BASELINE
        ));
        // The first segment starts at a whole pixel; later ones where the
        // previous segment ended.
        let mut x = Num::Int(BAR_LEFT);
        for (value, color) in segments.iter().zip(SEGMENT_COLORS) {
            let length = value * scale;
            svg.push(format!(
                r#"<rect x="{x}" y="{y}" width="{}" height="23" fill="{color}"/>"#,
                crate::svg::px(length)
            ));
            x = Num::Float(x.f64() + length);
        }
        svg.push(format!(
            r#"<text x="{}" y="{}">{:.2}</text>"#,
            Num::Float(x.f64() + VALUE_GAP),
            y + BASELINE,
            sum_compensated(*segments)
        ));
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
    fn profiled_reads_must_be_the_marked_misses() {
        let classes = Table::parse("round,width,plan,epoch,age,classes\n1,4,fresh,0,2,MHM\n");
        let profile =
            |rows: &str| Table::parse(&format!("round,width,plan,epoch,age,point\n{rows}"));
        assert!(matched(&profile("1,4,fresh,0,2,1\n1,4,fresh,0,2,3\n"), &classes).is_ok());
        assert!(matched(&profile("1,4,fresh,0,2,1\n"), &classes).is_err());
        assert!(matched(&profile("1,4,fresh,0,2,1\n1,4,fresh,0,2,2\n"), &classes).is_err());
        assert!(matched(&profile("1,4,fresh,0,2,1\n1,4,fresh,0,2,1\n"), &classes).is_err());
    }

    #[test]
    fn the_tail_is_the_slowest_tenth() {
        let mut text = String::from("load_ns,route_ns,admit_ns,total_ns\n");
        for i in (1..=20).rev() {
            writeln!(text, "{i}000,{i}00,{i}0,{i}0000").expect("write to a string");
        }
        let table = Table::parse(&text);
        let rows: Vec<Row<'_>> = table.rows().collect();
        let seen = tail(&rows).unwrap();
        assert_eq!((seen.size, seen.of), (2, 20));
        assert_eq!(seen.phases, [19.5, 1.95, 0.195]);
        assert_eq!(seen.total, 195.0);
        assert_eq!(seen.segments()[3], 195.0 - 19.5 - 1.95 - 0.195);
        assert!(tail(&[]).is_err());
    }
}
