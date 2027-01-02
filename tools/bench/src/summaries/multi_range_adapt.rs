//! The `adapt` and `costs` modes of the `multi_range` example: fixed
//! sessions and adaptive dispatchers under the same budget, over batches
//! that mix a hot set with new ranges, with the page cache warm or cold.
//!
//! Input rows as for `multi-range-shift`, with `scenario`, which starts
//! with `hot<n>` for the ranges of a batch drawn from the hot set; `pool`,
//! the size of that set; `budget`, the decoded bytes a reader may hold;
//! `resident`, the decoded bytes it held after the batch; and `switches`,
//! the ranges a dispatcher read by another path than the range before. The
//! session `adapt-none` caches nothing; the others are compared with it.
//!
//! Two tables per value size, over the later half of the batches of every
//! scenario, when the caches have filled. The first gives the median batch
//! time of each reader as a ratio to the median without a cache, and in
//! brackets its 95th percentile as a ratio to the same median. The second
//! gives what the reader did: the share of its cache probes that hit, the
//! most decoded bytes it held, and for a session named `adapt-` followed by
//! anything but `none`, `branches` or `leaves`, the mean changes of path
//! and the mean ranges read through leaves per batch.
use super::{Entry, Outcome, integer};
use crate::stats::{median, nearest_rank, sorted};
use std::{collections::BTreeMap, fmt::Write as _};

pub const ENTRY: Entry = Entry {
    name: "multi-range-adapt",
    usage: "< multi_range_adapt.csv",
    run: |input, _| summarize(input),
};

const REFERENCE: &str = "adapt-none";
const FIXED: [&str; 3] = [REFERENCE, "adapt-branches", "adapt-leaves"];
const NS_PER_MS: f64 = 1e6;
const MIB: f64 = 1_048_576.0;

/// One batch in one reader.
struct Trial {
    round: i64,
    ms: f64,
    hits: i64,
    misses: i64,
    switches: i64,
    leaves: i64,
    resident: i64,
}
/// Value bytes, page cache, hot ranges per batch, size of the hot set, budget.
type Case = (i64, String, i64, i64, i64);

fn size(bytes: i64) -> String {
    if bytes == 0 {
        "0".to_owned()
    } else {
        format!("{:.0} MiB", bytes as f64 / MIB)
    }
}

/// The batches of the later half of a scenario.
fn later(trials: &[Trial]) -> Vec<&Trial> {
    let last = trials.iter().map(|trial| trial.round).max().unwrap_or(0);
    trials
        .iter()
        .filter(|trial| 2 * trial.round > last)
        .collect()
}

/// # Errors
///
/// When a field is not an integer, a scenario does not start with `hot`
/// and a number, the table is empty, or a case lacks the session without a
/// cache.
pub fn summarize(input: &str) -> Outcome {
    let table = crate::table::Table::parse(input);
    let mut cases: BTreeMap<Case, BTreeMap<String, Vec<Trial>>> = BTreeMap::new();
    let mut order: Vec<String> = FIXED.map(str::to_owned).to_vec();
    for row in table.rows() {
        let field = |name| integer(row.get(name));
        let session = row.get("session").to_owned();
        if !order.contains(&session) {
            order.push(session.clone());
        }
        let scenario = row.get("scenario");
        let hot = scenario
            .strip_prefix("hot")
            .and_then(|rest| rest.split('-').next())
            .and_then(|count| count.parse::<i64>().ok())
            .ok_or_else(|| format!("no count of hot ranges in {scenario:?}"))?;
        cases
            .entry((
                field("value_bytes")?,
                row.get("cache").to_owned(),
                hot,
                field("pool")?,
                field("budget")?,
            ))
            .or_default()
            .entry(session)
            .or_default()
            .push(Trial {
                round: field("round")?,
                ms: field("ns")? as f64 / NS_PER_MS,
                hits: field("hits")?,
                misses: field("misses")?,
                switches: field("switches")?,
                leaves: field("by_leaves")?,
                resident: field("resident")?,
            });
    }
    if cases.is_empty() {
        return Err("the table has no rows".into());
    }
    let others: Vec<&String> = order.iter().filter(|name| *name != REFERENCE).collect();
    let short = |name: &str| name.trim_start_matches("adapt-").to_owned();
    let mut times = BTreeMap::<i64, String>::new();
    let mut deeds = BTreeMap::<i64, String>::new();
    for ((bytes, cache, hot, set, budget), sessions) in &cases {
        let Some(none) = sessions.get(REFERENCE) else {
            return Err(format!(
                "{cache}, hot {hot}, set {set}, budget {budget}: no session named {REFERENCE}"
            ));
        };
        let none = sorted(later(none).iter().map(|trial| trial.ms));
        let base = median(none.iter().copied());
        let head = format!("| {cache} | {hot} | {set} | {} |", size(*budget));
        let time = times.entry(*bytes).or_default();
        let deed = deeds.entry(*bytes).or_default();
        write!(
            time,
            "{head} {base:.3} ({:.2}) |",
            nearest_rank(&none, 95, 100) / base
        )
        .expect("write to a string");
        deed.push_str(&head);
        for name in &others {
            let Some(trials) = sessions.get(*name) else {
                time.push_str(" |");
                deed.push_str(" |");
                continue;
            };
            let part = later(trials);
            let ms = sorted(part.iter().map(|trial| trial.ms));
            write!(
                time,
                " {:.2} ({:.2}) |",
                median(ms.iter().copied()) / base,
                nearest_rank(&ms, 95, 100) / base
            )
            .expect("write to a string");
            let batches = part.len() as f64;
            let total = |of: fn(&Trial) -> i64| part.iter().map(|trial| of(trial)).sum::<i64>();
            let (hits, misses) = (total(|trial| trial.hits), total(|trial| trial.misses));
            let held = part.iter().map(|trial| trial.resident).max().unwrap_or(0);
            let rate = if hits + misses == 0 {
                "no probes".to_owned()
            } else {
                format!("{:.2}", hits as f64 / (hits + misses) as f64)
            };
            write!(deed, " {rate}, {:.1} MiB", held as f64 / MIB).expect("write to a string");
            if !FIXED.contains(&name.as_str()) {
                write!(
                    deed,
                    ", {:.1} changes, {:.0} leaves",
                    total(|trial| trial.switches) as f64 / batches,
                    total(|trial| trial.leaves) as f64 / batches
                )
                .expect("write to a string");
            }
            deed.push_str(" |");
        }
        time.push('\n');
        deed.push('\n');
    }
    let mut out = String::new();
    for (bytes, time) in &times {
        if !out.is_empty() {
            out.push('\n');
        }
        let columns = |first: &str| {
            let mut line = format!("| page cache | hot of 64 | hot set | budget |{first}");
            let mut rule = "| --- | ---: | ---: | ---: |".to_owned();
            if !first.is_empty() {
                rule.push_str(" ---: |");
            }
            for name in &others {
                write!(line, " {} |", short(name)).expect("write to a string");
                rule.push_str(" ---: |");
            }
            format!("{line}\n{rule}\n")
        };
        writeln!(
            out,
            "Values of {bytes} bytes: median batch time, and its 95th percentile, over the median without a cache\n"
        )
        .expect("write to a string");
        out.push_str(&columns(" none ms |"));
        out.push_str(time);
        writeln!(
            out,
            "\nValues of {bytes} bytes: probes that hit, most decoded bytes held, and per batch the changes of path and the ranges read through leaves\n"
        )
        .expect("write to a string");
        out.push_str(&columns(""));
        out.push_str(&deeds[bytes]);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    const HEADER: &str = "value_bytes,store_bytes,session,cache_limit,cache,round,layout,len,degree,ranges,rows,distinct,strategy,ns,pages_read,cached_pages,cached_bytes,scans,admitted,levels,hits,misses,pool,by_branches,by_leaves,scenario,switches,resident,budget\n";

    /// Four batches, of which the later two count: 4 ms without a cache, a
    /// pool of leaves at 1 ms, and a dispatcher at 2 ms that changes path
    /// three times a batch.
    fn input() -> String {
        let mut text = HEADER.to_owned();
        for round in 0..4 {
            let late = round >= 2;
            for (session, ms, hits, misses, leaves, switches, resident) in [
                ("adapt-none", 4, 0, 0, 0, 0, 0),
                (
                    "adapt-leaves",
                    if late { 1 } else { 9 },
                    90,
                    10,
                    0,
                    0,
                    2_097_152,
                ),
                (
                    "adapt-improved",
                    if late { 2 } else { 9 },
                    30,
                    10,
                    40,
                    3,
                    1_048_576,
                ),
            ] {
                writeln!(
                    text,
                    "8,1048576,{session},0,warm,{round},scattered,16,1,64,1024,1024,x,{ms}000000,0,0,0,64,0,4,{hits},{misses},256,0,{leaves},hot56-set256-16m,{switches},{resident},16777216"
                )
                .unwrap();
            }
        }
        text
    }

    #[test]
    fn the_later_half_of_every_scenario() {
        let report = summarize(&input()).unwrap();
        let lines: Vec<&str> = report.lines().collect();
        assert!(lines[0].starts_with("Values of 8 bytes: median batch time"));
        assert_eq!(
            lines[2],
            "| page cache | hot of 64 | hot set | budget | none ms | branches | leaves | improved |"
        );
        assert_eq!(
            lines[4],
            "| warm | 56 | 256 | 16 MiB | 4.000 (1.00) | | 0.25 (0.25) | 0.50 (0.50) |"
        );
        assert!(lines[6].starts_with("Values of 8 bytes: probes that hit"));
        assert_eq!(
            lines[8],
            "| page cache | hot of 64 | hot set | budget | branches | leaves | improved |"
        );
        assert_eq!(
            lines[10],
            "| warm | 56 | 256 | 16 MiB | | 0.90, 2.0 MiB | 0.75, 1.0 MiB, 3.0 changes, 40 leaves |"
        );
        assert_eq!(lines.len(), 11);
    }

    #[test]
    fn incomplete_input_is_rejected() {
        assert!(summarize(HEADER).is_err());
        let without: String = input()
            .lines()
            .filter(|line| !line.contains("adapt-none"))
            .fold(String::new(), |text, line| text + line + "\n");
        assert!(summarize(&without).is_err());
        assert!(summarize(&input().replace("hot56", "warm")).is_err());
    }
}
