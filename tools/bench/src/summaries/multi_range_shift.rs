//! The `shift` mode of the `multi_range` example: kept sessions and
//! adaptive dispatchers over batches whose ranges change on the way.
//!
//! Input rows as for `multi-range-pool`, with `scenario`, the name of a
//! sequence of batches, and `by_branches` and `by_leaves`, the ranges of a
//! batch that an adaptive dispatcher read by its branch path and by its
//! leaf path. The session `pool-none` caches nothing; the others are
//! compared with it.
//!
//! One table per value size. A sequence is cut into thirds of its batches,
//! since a `shift` sequence changes its ranges at those points. A cell is
//! the median batch time of the session in a third, as a ratio to the
//! session without a cache; for a session named `pool-adaptive…` it also
//! gives the mean ranges per batch read by branches and by leaves.
use super::{Entry, Outcome, integer};
use crate::{stats::median, table::Table};
use std::{collections::BTreeMap, fmt::Write as _};

pub const ENTRY: Entry = Entry {
    name: "multi-range-shift",
    usage: "< multi_range_shift.csv",
    run: |input, _| summarize(input),
};

const REFERENCE: &str = "pool-none";
const NS_PER_MS: f64 = 1e6;
const THIRDS: usize = 3;

/// One batch in one session: its number, time, and the ranges read by
/// branches and by leaves.
type Trial = (i64, f64, i64, i64);
/// Value bytes, keys per range, scenario.
type Case = (i64, i64, String);

fn mean(values: impl Iterator<Item = i64>) -> f64 {
    let (mut sum, mut count) = (0.0, 0.0);
    for value in values {
        sum += value as f64;
        count += 1.0;
    }
    sum / count
}

/// # Errors
///
/// When a field is not an integer, the table is empty, or a case lacks the
/// session without a cache or holds other batches for one session than for
/// another.
pub fn summarize(input: &str) -> Outcome {
    let table = Table::parse(input);
    let mut cases: BTreeMap<Case, BTreeMap<String, Vec<Trial>>> = BTreeMap::new();
    let mut order: Vec<String> = Vec::new();
    for row in table.rows() {
        let field = |name| integer(row.get(name));
        let session = row.get("session").to_owned();
        if !order.contains(&session) {
            order.push(session.clone());
        }
        cases
            .entry((
                field("value_bytes")?,
                field("len")?,
                row.get("scenario").to_owned(),
            ))
            .or_default()
            .entry(session)
            .or_default()
            .push((
                field("round")?,
                field("ns")? as f64 / NS_PER_MS,
                field("by_branches")?,
                field("by_leaves")?,
            ));
    }
    if cases.is_empty() {
        return Err("the table has no rows".into());
    }
    let others: Vec<&String> = order.iter().filter(|name| *name != REFERENCE).collect();
    let mut out = String::new();
    let mut value = None;
    for ((bytes, len, scenario), mut sessions) in cases {
        if value != Some(bytes) {
            if value.is_some() {
                out.push('\n');
            }
            value = Some(bytes);
            writeln!(out, "Values of {bytes} bytes\n").expect("write to a string");
            out.push_str("| keys per range | sequence | batches | none ms |");
            for name in &others {
                write!(out, " {} |", name.trim_start_matches("pool-")).expect("write to a string");
            }
            out.push_str("\n| ---: | --- | --- | ---: |");
            out.push_str(&" ---: |".repeat(others.len()));
            out.push('\n');
        }
        for trials in sessions.values_mut() {
            trials.sort_by_key(|trial| trial.0);
        }
        let Some(none) = sessions.get(REFERENCE) else {
            return Err(format!("{scenario} {len}: no session named {REFERENCE}"));
        };
        let third = none.len() / THIRDS;
        if third == 0 {
            return Err(format!("{scenario} {len}: fewer than {THIRDS} batches"));
        }
        for part in 0..THIRDS {
            let within = |trials: &[Trial]| trials[part * third..(part + 1) * third].to_vec();
            let base = median(within(none).iter().map(|trial| trial.1));
            write!(
                out,
                "| {len} | {scenario} | {} to {} | {base:.3} |",
                part * third,
                (part + 1) * third - 1
            )
            .expect("write to a string");
            for name in &others {
                let Some(trials) = sessions.get(*name) else {
                    out.push_str(" |");
                    continue;
                };
                if trials.len() != none.len() {
                    return Err(format!(
                        "{scenario} {len}: {name} holds other batches than {REFERENCE}"
                    ));
                }
                let part = within(trials);
                let ratio = median(part.iter().map(|trial| trial.1)) / base;
                if name.starts_with("pool-adaptive") {
                    write!(
                        out,
                        " {ratio:.2} ({:.0} branches, {:.0} leaves) |",
                        mean(part.iter().map(|trial| trial.2)),
                        mean(part.iter().map(|trial| trial.3))
                    )
                    .expect("write to a string");
                } else {
                    write!(out, " {ratio:.2} |").expect("write to a string");
                }
            }
            out.push('\n');
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    const HEADER: &str = "value_bytes,store_bytes,session,cache_limit,cache,round,layout,len,degree,ranges,rows,distinct,strategy,ns,pages_read,cached_pages,cached_bytes,scans,admitted,levels,hits,misses,pool,by_branches,by_leaves,scenario\n";

    /// Six batches: 4 ms without a cache; a pool of leaves that takes 1 ms
    /// except in the middle third; a dispatcher that reads by leaves in the
    /// last third only.
    fn input() -> String {
        let mut text = HEADER.to_owned();
        for round in 0..6 {
            let middle = (2..4).contains(&round);
            let (adaptive_ms, leaves) = if round < 4 { (4, 0) } else { (2, 60) };
            for (session, ms, leaves) in [
                ("pool-none", 4, 0),
                ("pool-all-1m", if middle { 5 } else { 1 }, 0),
                ("pool-adaptive", adaptive_ms, leaves),
            ] {
                writeln!(
                    text,
                    "8,1048576,{session},0,warm,{round},dense,16,1,64,1024,1024,x,{ms}000000,0,0,0,64,0,4,0,0,1,4,{leaves},shift"
                )
                .unwrap();
            }
        }
        text
    }

    #[test]
    fn a_row_for_every_third_of_a_sequence() {
        let report = summarize(&input()).unwrap();
        let lines: Vec<&str> = report.lines().collect();
        assert_eq!(lines[0], "Values of 8 bytes");
        assert_eq!(
            lines[2],
            "| keys per range | sequence | batches | none ms | all-1m | adaptive |"
        );
        assert_eq!(
            lines[4],
            "| 16 | shift | 0 to 1 | 4.000 | 0.25 | 1.00 (4 branches, 0 leaves) |"
        );
        assert_eq!(
            lines[5],
            "| 16 | shift | 2 to 3 | 4.000 | 1.25 | 1.00 (4 branches, 0 leaves) |"
        );
        assert_eq!(
            lines[6],
            "| 16 | shift | 4 to 5 | 4.000 | 0.25 | 0.50 (4 branches, 60 leaves) |"
        );
        assert_eq!(lines.len(), 7);
    }

    #[test]
    fn incomplete_runs_are_rejected() {
        assert!(summarize(HEADER).is_err());
        let without: String = input()
            .lines()
            .filter(|line| !line.contains("pool-none"))
            .fold(String::new(), |text, line| text + line + "\n");
        assert!(summarize(&without).is_err());
        let fewer: String = input()
            .lines()
            .filter(|line| !(line.contains("pool-all-1m") && line.contains(",warm,3,")))
            .fold(String::new(), |text, line| text + line + "\n");
        assert!(summarize(&fewer).is_err());
    }
}
