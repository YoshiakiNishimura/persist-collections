//! Point reads by cache outcome: the share of misses among all reads and
//! among the slowest 1%, per read width, writer age and cache policy.
//!
//! Two tables are joined. The class table labels every point read of a batch
//! with one letter; the timing table holds the time of the same reads. A
//! batch is identified by plan, round, width, epoch and age, and the join
//! must be exact in both directions.
use super::{Chart, Entry, Outcome, ensure};
use crate::cast;
use crate::{
    pyfmt::grouped_int,
    stats::nearest_rank,
    svg::{Svg, px},
    table::{Row, Table},
};
use persist_collections::{group_by, sort_by};
use std::{collections::BTreeMap, fmt::Write};

pub const ENTRY: Entry = Entry {
    name: "classes",
    inputs: &["measurements/classes385.csv", "measurements/cache384.csv"],
    output: "measurements/classes385.svg",
    build: |tables| build(&tables[0], &tables[1]),
};

/// The columns that identify one batch of reads in both tables.
const BATCH: [&str; 5] = ["plan", "round", "width", "epoch", "age"];
/// A plan of the timing run that the class run did not repeat.
const UNLABELLED: &str = "inherit";
/// Class letters in table order; the last is a cache miss.
const CLASSES: [char; 3] = ['O', 'H', 'M'];
const MISS: char = 'M';
/// A writer age up to this many batches counts as early.
const EARLY_AGES: i64 = 4;
/// Two widths, early and later ages, two policies.
const GROUPS: usize = 8;
/// The slow tail starts at the 99th percentile by nearest rank.
const TAIL: (usize, usize) = (99, 100);
const NS_PER_US: f64 = 1e3;

// Pixel geometry of the archived chart.
const FIRST_ROW: i64 = 51;
const ROW_STEP: i64 = 47;
/// Text baseline below the top of a bar.
const BASELINE: i64 = 16;
/// Left edges of the two bar columns: all reads, slowest reads.
const COLUMNS: [i64; 2] = [225, 570];
/// Pixels per percentage point.
const PX_PER_PERCENT: f64 = 2.7;
/// Space between the end of a bar and its value.
const VALUE_GAP: f64 = 6.0;

/// One read: its time in nanoseconds and its class letter. The derived order
/// is by time and then by letter, which fixes the order of tied reads.
type Read = (i64, char);

fn batch<'a>(row: &Row<'a>) -> [&'a str; 5] {
    BATCH.map(|column| row.get(column))
}

/// Read width, whether the writer is past its early batches, and plan. The
/// derived order lists early ages first within a width.
type Group<'a> = (i64, bool, &'a str);

/// Join the timing rows with their class letters.
fn join<'a>(classes: &'a Table, timings: &'a Table) -> Result<Vec<(Group<'a>, Read)>, String> {
    let mut labels: BTreeMap<[&str; 5], &str> = classes
        .rows()
        .map(|r| (batch(&r), r.get("classes")))
        .collect();
    let mut reads = Vec::new();
    for row in timings.rows().filter(|r| r.get("plan") != UNLABELLED) {
        let key = batch(&row);
        let tag = labels
            .remove(&key)
            .ok_or_else(|| format!("batch {key:?} has no class labels"))?;
        let times: Vec<i64> = row
            .get("points_ns")
            .split_whitespace()
            .map(|t| t.parse().map_err(|_| format!("{t:?} is not a time")))
            .collect::<Result<_, _>>()?;
        // Both tables list one read fewer than the width of the batch.
        let listed = row.int("width") - 1;
        ensure(
            tag.chars().count() == times.len() && cast::to_i64(times.len()) == listed,
            || format!("batch {key:?} must list {listed} reads in both tables"),
        )?;
        let group = (
            row.int("width"),
            row.int("age") > EARLY_AGES,
            row.get("plan"),
        );
        reads.extend(times.into_iter().zip(tag.chars()).map(|read| (group, read)));
    }
    ensure(labels.is_empty(), || {
        format!("{} labelled batches have no timing", labels.len())
    })?;
    Ok(reads)
}

/// Percentage of misses among reads.
fn miss_share(reads: &[Read]) -> f64 {
    let misses = reads.iter().filter(|r| r.1 == MISS).count();
    (100 * misses) as f64 / reads.len() as f64
}

/// The count of a class and its 99th percentile time in µs.
fn cell(reads: &[Read], class: char) -> String {
    let times: Vec<i64> = reads.iter().filter(|r| r.1 == class).map(|r| r.0).collect();
    if times.is_empty() {
        return "0 / —".into();
    }
    format!(
        "{} / {:.2}",
        grouped_int(cast::to_i64(times.len())),
        nearest_rank(&times, TAIL.0, TAIL.1) as f64 / NS_PER_US
    )
}

/// The chart of this experiment, from its archived tables.
///
/// # Errors
///
/// When the table is not the complete run this chart draws. The message names the first difference.
pub fn build(classes: &Table, timings: &Table) -> Outcome {
    let groups = group_by(join(classes, timings)?, |(group, _)| *group);
    ensure(groups.counts().len() == GROUPS, || {
        format!("expected {GROUPS} groups, found {}", groups.counts().len())
    })?;
    let mut svg = Svg::new([
        r#"<svg xmlns="http://www.w3.org/2000/svg" width="934" height="444">"#,
        r##"<rect width="100%" height="100%" fill="#f7fafc"/>"##,
        r##"<g font-family="sans-serif" font-size="14" fill="#16344c">"##,
        r#"<text x="18" y="28">Reads / age / policy</text><text x="225" y="28">Miss share · all points</text><text x="570" y="28">Miss share · slowest 1% (ties included)</text>"#,
    ]);
    let mut notes = String::new();
    for (i, ((width, later, plan), members)) in groups.iter().enumerate() {
        let reads = sort_by(members.iter().map(|(_, read)| *read), Ord::cmp);
        let cutoff = nearest_rank(&reads, TAIL.0, TAIL.1).0;
        let slow: Vec<Read> = reads.iter().copied().filter(|r| r.0 >= cutoff).collect();
        let age = if *later { "later" } else { "first4" };
        let name = format!("{width} / {age} / {plan}");
        let y = FIRST_ROW + ROW_STEP * cast::to_i64(i);
        svg.push(format!(
            r#"<text x="18" y="{}">{name}</text>"#,
            y + BASELINE
        ));
        for (x, sample) in COLUMNS.into_iter().zip([&reads, &slow]) {
            let percent = miss_share(sample);
            let length = PX_PER_PERCENT * percent;
            svg.push(format!(
                r##"<rect x="{x}" y="{y}" width="{}" height="20" fill="#087768"/><text x="{}" y="{}">{percent:.1}%</text>"##,
                px(length),
                px(x as f64 + length + VALUE_GAP),
                y + BASELINE,
            ));
        }
        let cells = CLASSES.map(|class| cell(&reads, class)).join("|");
        let tails = CLASSES
            .map(|class| slow.iter().filter(|r| r.1 == class).count().to_string())
            .join("/");
        writeln!(
            notes,
            "|{name}|{cells}|{:.2}|{tails}|",
            cutoff as f64 / NS_PER_US
        )
        .expect("write to a string");
    }
    Ok(Chart {
        svg: svg.finish("</g></svg>"),
        notes,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    const KEYS: &str = "plan,round,width,epoch,age";

    #[test]
    fn the_join_is_exact_in_both_directions() {
        let classes = Table::parse(&format!("{KEYS},classes\nfresh,1,3,0,5,HM\n"));
        let timed = |rows: &str| Table::parse(&format!("{KEYS},points_ns\n{rows}"));
        let both = timed("fresh,1,3,0,5,70 90\ninherit,1,3,0,5,1 2\n");
        let reads = join(&classes, &both).unwrap();
        assert_eq!(
            reads,
            [
                ((3, true, "fresh"), (70, 'H')),
                ((3, true, "fresh"), (90, 'M'))
            ]
        );
        // A read too few, a batch without labels, and a label without a batch.
        assert!(join(&classes, &timed("fresh,1,3,0,5,70\n")).is_err());
        assert!(join(&classes, &timed("retag,1,3,0,5,70 90\n")).is_err());
        assert!(join(&classes, &timed("inherit,1,3,0,5,70 90\n")).is_err());
    }

    #[test]
    fn shares_and_cells() {
        let reads = [(1000, 'H'), (2000, 'M'), (2000, 'O'), (5000, 'M')];
        assert_eq!(miss_share(&reads), 50.0);
        assert_eq!(cell(&reads, 'M'), "2 / 5.00");
        assert_eq!(cell(&[], 'O'), "0 / —");
        let many: Vec<Read> = (1..=1200).map(|t| (t * 1000, 'H')).collect();
        assert_eq!(cell(&many, 'H'), "1,200 / 1188.00");
    }
}
