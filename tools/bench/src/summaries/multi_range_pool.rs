//! The `pool` mode of the `multi_range` example: ranges read through
//! `try_visit_range_borrowed` in sessions whose pool holds leaves, and
//! through `AdaptiveRanges`, over batches that recur.
//!
//! Input rows as for `multi-range-memo`, with `by_leaves`: the ranges of
//! the batch that an adaptive dispatcher read by its leaf path. The
//! sessions are `pool-none` (no cache), which the others are compared
//! with, and any others; a session named `pool-all-…` holds leaves in its
//! pool, and one named `pool-adaptive-…` chooses a path for every range.
//!
//! One table per value size and cache state. A cell is the median batch
//! time of the session as a ratio to the session without a cache, over the
//! second half of the batches, when a pool has seen every batch of its
//! case. For a pool of leaves the cell also gives the encoded bytes it held
//! at the end, and for an adaptive session the ranges per batch it read by
//! its leaf path.
use super::{Entry, Outcome, integer};
use crate::{stats::median, table::Table};
use std::{collections::BTreeMap, fmt::Write as _};

pub const ENTRY: Entry = Entry {
    name: "multi-range-pool",
    usage: "< multi_range_pool.csv",
    run: |input, _| summarize(input),
};

const STATES: [&str; 2] = ["warm", "cold"];
const REFERENCE: &str = "pool-none";
const NS_PER_MS: f64 = 1e6;
const KIB: i64 = 1024;

/// One batch in one session: its number, time, bytes held and ranges read
/// by the leaf path.
type Trial = (i64, f64, i64, i64);
/// Layout, keys per range, pool (a pool of 0, every batch new, sorts last).
type Case = (String, i64, i64);
/// The sessions of a case by name, with the limit of each.
type Sessions = BTreeMap<String, (i64, Vec<Trial>)>;

/// The trials of the second half of a session's batches.
fn late(trials: &[Trial]) -> Vec<Trial> {
    let mut sorted = trials.to_vec();
    sorted.sort_by_key(|trial| trial.0);
    sorted.split_off(sorted.len() / 2)
}

fn pool(count: i64) -> String {
    match count {
        i64::MAX => "new every time".to_owned(),
        1 => "the same batch".to_owned(),
        _ => format!("{count} batches in turn"),
    }
}

/// # Errors
///
/// When a field is not an integer, a cache state is unknown, the table is
/// empty, or a case lacks the session without a cache or holds other batches
/// for one session than for another.
pub fn summarize(input: &str) -> Outcome {
    let table = Table::parse(input);
    let mut groups: BTreeMap<(i64, usize), BTreeMap<Case, Sessions>> = BTreeMap::new();
    // Sessions in the order of their first row, with the limit of each.
    let mut order: Vec<(String, i64)> = Vec::new();
    for row in table.rows() {
        let field = |name| integer(row.get(name));
        let state = STATES
            .iter()
            .position(|name| *name == row.get("cache"))
            .ok_or_else(|| format!("unknown cache state {:?}", row.get("cache")))?;
        let session = row.get("session").to_owned();
        let limit = field("cache_limit")?;
        if !order.iter().any(|(name, _)| *name == session) {
            order.push((session.clone(), limit));
        }
        let drawn = match field("pool")? {
            0 => i64::MAX,
            count => count,
        };
        groups
            .entry((field("value_bytes")?, state))
            .or_default()
            .entry((row.get("layout").to_owned(), field("len")?, drawn))
            .or_default()
            .entry(session)
            .or_insert_with(|| (limit, Vec::new()))
            .1
            .push((
                field("round")?,
                field("ns")? as f64 / NS_PER_MS,
                field("cached_bytes")?,
                field("by_leaves")?,
            ));
    }
    if groups.is_empty() {
        return Err("the table has no rows".into());
    }
    let others: Vec<&(String, i64)> = order.iter().filter(|(name, _)| name != REFERENCE).collect();
    let mut out = String::new();
    for ((value, state), cases) in groups {
        if !out.is_empty() {
            out.push('\n');
        }
        writeln!(
            out,
            "Values of {value} bytes, page cache {}\n",
            STATES[state]
        )
        .expect("write to a string");
        out.push_str("| layout | keys per range | batches | none ms |");
        for (name, _) in &others {
            let short = name.trim_start_matches("pool-").trim_start_matches("memo-");
            write!(out, " {short} |").expect("write to a string");
        }
        out.push_str("\n| --- | ---: | --- | ---: |");
        out.push_str(&" ---: |".repeat(others.len()));
        out.push('\n');
        for ((layout, len, drawn), sessions) in cases {
            let Some((_, none)) = sessions.get(REFERENCE) else {
                return Err(format!("{layout} {len}: no session named {REFERENCE}"));
            };
            let base = median(late(none).iter().map(|trial| trial.1));
            write!(out, "| {layout} | {len} | {} | {base:.3} |", pool(drawn))
                .expect("write to a string");
            for (name, _) in &others {
                let Some((_, trials)) = sessions.get(name) else {
                    out.push_str(" |");
                    continue;
                };
                if trials.len() != none.len() {
                    return Err(format!(
                        "{layout} {len}: {name} holds other batches than {REFERENCE}"
                    ));
                }
                let late = late(trials);
                let ratio = median(late.iter().map(|trial| trial.1)) / base;
                if name.starts_with("pool-all-") {
                    let held = late.last().map_or(0, |trial| trial.2);
                    write!(out, " {ratio:.2} ({} KiB) |", (held + KIB - 1) / KIB)
                        .expect("write to a string");
                } else if name.starts_with("pool-adaptive-") {
                    let leaves = median(late.iter().map(|trial| trial.3 as f64));
                    write!(out, " {ratio:.2} ({leaves:.0} by leaves) |")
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

    const HEADER: &str = "value_bytes,store_bytes,session,cache_limit,cache,round,layout,len,degree,ranges,rows,distinct,strategy,ns,pages_read,cached_pages,cached_bytes,scans,admitted,levels,hits,misses,pool,by_branches,by_leaves\n";

    /// Four batches of one case out of a pool of one: 4 ms without a cache,
    /// 1 ms with the leaves held, and a dispatcher that reads by leaves
    /// from the third batch on.
    fn input() -> String {
        let mut text = HEADER.to_owned();
        for round in 0..4 {
            let (adaptive_ms, leaves) = if round < 2 { (4, 0) } else { (2, 60) };
            for (session, strategy, ms, held, leaves) in [
                ("pool-none", "api-given", 4, 0, 0),
                ("pool-branches", "cached-given", 3, 500, 0),
                ("pool-all-1m", "borrowed-each", 1, 2000, 0),
                (
                    "pool-adaptive-64",
                    "adaptive-each",
                    adaptive_ms,
                    2000,
                    leaves,
                ),
            ] {
                writeln!(
                    text,
                    "8,1048576,{session},0,warm,{round},dense,16,1,64,1024,1024,{strategy},{ms}000000,0,0,{held},64,0,4,0,0,1,0,{leaves}"
                )
                .unwrap();
            }
        }
        text
    }

    #[test]
    fn ratios_with_what_a_pool_held_and_a_dispatcher_chose() {
        let report = summarize(&input()).unwrap();
        let lines: Vec<&str> = report.lines().collect();
        assert_eq!(lines[0], "Values of 8 bytes, page cache warm");
        assert_eq!(
            lines[2],
            "| layout | keys per range | batches | none ms | branches | all-1m | adaptive-64 |"
        );
        assert_eq!(
            lines[4],
            "| dense | 16 | the same batch | 4.000 | 0.75 | 0.25 (2 KiB) | 0.50 (60 by leaves) |"
        );
        assert_eq!(lines.len(), 5);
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
