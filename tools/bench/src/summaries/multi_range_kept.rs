//! The `kept` mode of the `multi_range` example: sessions that a reader
//! keeps over many batches, by the byte limit of their branch cache.
//!
//! Input rows as for `multi-range`, with the scans of the batch, the branch
//! pages the trial admitted to the session's cache and the branch pages one
//! descent can miss. A round is one batch. The strategy of a row is a
//! schedule read either without a cache (`api-`) or through the session's
//! branch cache (`cached-`); the session without a cache is the reference.
//!
//! The hit rate is counted where the rows have `hits` and `misses`, the
//! branch probes of the descents as the session reports them. Runs made
//! before the session counted lack the two columns; for them the rate is
//! derived: a batch needs `scans * levels` branch pages, and those it did
//! not admit it had. A cache too small to admit a page at all would count
//! as always hitting by that; the limits of the example are above a page.
//! The report ends with a line that says which of the two it used.
//! `multi-range-hit-rates` prints both for a run that has the columns.
//!
//! `multi-range-kept` prints every arm of every case. `multi-range-break-even`
//! prints, per schedule, the time of every limit as a ratio to the session
//! without a cache: below one, the cache paid. `multi-range-steady` prints
//! the batches of a case in four quarters, to show when a cache stops
//! filling and what it gives from then on.
use super::{Entry, Outcome, integer};
use crate::{
    stats::{median, nearest_rank, sorted},
    table::Table,
};
use std::{collections::BTreeMap, fmt::Write as _};

pub const ENTRY: Entry = Entry {
    name: "multi-range-kept",
    usage: "< multi_range_kept.csv",
    run: |input, _| arms(input),
};

pub const BREAK_EVEN: Entry = Entry {
    name: "multi-range-break-even",
    usage: "< multi_range_kept.csv",
    run: |input, _| break_even(input),
};

pub const HIT_RATES: Entry = Entry {
    name: "multi-range-hit-rates",
    usage: "< multi_range_kept.csv",
    run: |input, _| hit_rates(input),
};

pub const STEADY: Entry = Entry {
    name: "multi-range-steady",
    usage: "< multi_range_steady.csv",
    run: |input, _| steady(input),
};

/// The parts the batches of a case are cut into, in order.
const QUARTERS: usize = 4;

const STATES: [&str; 2] = ["warm", "cold"];
const NS_PER_MS: f64 = 1e6;
const KIB: i64 = 1024;
/// The batches at the end of a case that show a cache after it has filled.
const TAIL: i64 = 10;

/// Value size, cache state, schedule.
type Group = (i64, usize, String);
/// Layout, keys per range, degree, ranges.
type Case = (String, i64, i64, i64);

/// One batch in one session.
struct Trial {
    round: i64,
    ms: f64,
    pages: f64,
    needed: i64,
    admitted: i64,
    /// Hits and misses of the branch probes, where the run counted them.
    probes: Option<(i64, i64)>,
    /// Bytes in the cache after the batch.
    held: i64,
}

/// One session over the batches of a case.
struct Arm {
    limit: i64,
    held: i64,
    trials: Vec<Trial>,
}

/// What the report says of an arm.
struct Figures {
    median: f64,
    p95: f64,
    pages: f64,
    hits: f64,
    late_hits: f64,
}

impl Arm {
    /// Counted where every trial has its probes, derived otherwise.
    fn hits(trials: &[&Trial]) -> f64 {
        Self::counted(trials).unwrap_or_else(|| Self::derived(trials))
    }

    fn counted(trials: &[&Trial]) -> Option<f64> {
        let (mut hits, mut misses) = (0, 0);
        for trial in trials {
            let (hit, miss) = trial.probes?;
            hits += hit;
            misses += miss;
        }
        Some(if hits + misses == 0 {
            0.0
        } else {
            hits as f64 / (hits + misses) as f64
        })
    }

    fn derived(trials: &[&Trial]) -> f64 {
        let needed: i64 = trials.iter().map(|trial| trial.needed).sum();
        let admitted: i64 = trials.iter().map(|trial| trial.admitted).sum();
        if needed == 0 {
            0.0
        } else {
            1.0 - admitted as f64 / needed as f64
        }
    }

    fn figures(&self) -> Figures {
        let times = sorted(self.trials.iter().map(|trial| trial.ms));
        let last = self
            .trials
            .iter()
            .map(|trial| trial.round)
            .max()
            .unwrap_or(0);
        let all: Vec<&Trial> = self.trials.iter().collect();
        let late: Vec<&Trial> = self
            .trials
            .iter()
            .filter(|trial| trial.round > last - TAIL)
            .collect();
        Figures {
            median: median(times.iter().copied()),
            p95: nearest_rank(&times, 95, 100),
            pages: median(self.trials.iter().map(|trial| trial.pages)),
            hits: if self.limit == 0 {
                0.0
            } else {
                Self::hits(&all)
            },
            late_hits: if self.limit == 0 {
                0.0
            } else {
                Self::hits(&late)
            },
        }
    }
}

fn bytes(count: i64) -> String {
    if count == 0 {
        "none".to_owned()
    } else if count >= KIB * KIB {
        format!("{} MiB", count / KIB / KIB)
    } else {
        format!("{} KiB", count / KIB)
    }
}

/// The arms of every case by byte limit, grouped for the report.
type Groups = BTreeMap<Group, BTreeMap<Case, BTreeMap<i64, Arm>>>;

fn parse(input: &str) -> Result<Groups, String> {
    let table = Table::parse(input);
    let counted = table.has("hits") && table.has("misses");
    let mut groups = Groups::new();
    for row in table.rows() {
        let field = |name| integer(row.get(name));
        let strategy = row.get("strategy");
        let schedule = strategy
            .strip_prefix("api-")
            .or_else(|| strategy.strip_prefix("cached-"))
            .ok_or_else(|| format!("{strategy:?} is not a schedule of the library"))?;
        let state = STATES
            .iter()
            .position(|name| *name == row.get("cache"))
            .ok_or_else(|| format!("unknown cache state {:?}", row.get("cache")))?;
        let limit = field("cache_limit")?;
        if strategy.starts_with("api-") != (limit == 0) {
            return Err(format!("{strategy} in a session with a limit of {limit}"));
        }
        let case = (
            row.get("layout").to_owned(),
            field("len")?,
            field("degree")?,
            field("ranges")?,
        );
        let arm = groups
            .entry((field("value_bytes")?, state, schedule.to_owned()))
            .or_default()
            .entry(case)
            .or_default()
            .entry(limit)
            .or_insert_with(|| Arm {
                limit,
                held: 0,
                trials: Vec::new(),
            });
        arm.held = arm.held.max(field("cached_bytes")?);
        let round = field("round")?;
        if arm.trials.iter().any(|trial| trial.round == round) {
            return Err(format!("batch {round} repeats for {strategy} at {limit}"));
        }
        arm.trials.push(Trial {
            round,
            ms: field("ns")? as f64 / NS_PER_MS,
            pages: field("pages_read")? as f64,
            needed: field("scans")? * field("levels")?,
            admitted: field("admitted")?,
            probes: if counted {
                Some((field("hits")?, field("misses")?))
            } else {
                None
            },
            held: field("cached_bytes")?,
        });
    }
    if groups.is_empty() {
        return Err("the table has no rows".into());
    }
    for cases in groups.values() {
        for (case, arms) in cases {
            let batches = |arm: &Arm| {
                let mut rounds: Vec<i64> = arm.trials.iter().map(|trial| trial.round).collect();
                rounds.sort_unstable();
                rounds
            };
            let Some(none) = arms.get(&0) else {
                return Err(format!("{case:?}: no session without a cache"));
            };
            if arms.values().any(|arm| batches(arm) != batches(none)) {
                return Err(format!(
                    "{case:?}: the sessions do not hold the same batches"
                ));
            }
        }
    }
    Ok(groups)
}

fn title(out: &mut String, (value, state, schedule): &Group) {
    if !out.is_empty() {
        out.push('\n');
    }
    writeln!(
        out,
        "Values of {value} bytes, page cache {}, schedule {schedule}\n",
        STATES[*state]
    )
    .expect("write to a string");
}

/// End a report with where its hit rates come from.
fn source(out: &mut String, input: &str) {
    let table = Table::parse(input);
    out.push_str(if table.has("hits") && table.has("misses") {
        "\nHit rates: counted by the session.\n"
    } else {
        "\nHit rates: derived from the admissions; the run did not count the probes.\n"
    });
}

/// The hit rate of every arm both ways: counted by the session, and derived
/// from the admissions as it was before the session counted. The last line
/// gives the largest difference.
///
/// # Errors
///
/// As [`arms`], and when the run lacks the `hits` and `misses` columns.
pub fn hit_rates(input: &str) -> Outcome {
    let mut out = String::new();
    let mut worst: f64 = 0.0;
    for (group, cases) in parse(input)? {
        title(&mut out, &group);
        out.push_str(
            "| layout | keys per range | degree | ranges | limit | counted | derived | difference |\n| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |\n",
        );
        for ((layout, len, degree, ranges), arms) in cases {
            for arm in arms.values().filter(|arm| arm.limit > 0) {
                let trials: Vec<&Trial> = arm.trials.iter().collect();
                let counted = Arm::counted(&trials)
                    .ok_or("the run has no hits and misses to compare with")?;
                let derived = Arm::derived(&trials);
                worst = worst.max((counted - derived).abs());
                writeln!(
                    out,
                    "| {layout} | {len} | {degree} | {ranges} | {} | {counted:.3} | {derived:.3} | {:+.3} |",
                    bytes(arm.limit),
                    counted - derived
                )
                .expect("write to a string");
            }
        }
    }
    writeln!(out, "\nLargest difference: {worst:.3}").expect("write to a string");
    Ok(out)
}

/// Every arm: what its cache held, how often it had the branch a descent
/// needed, the pages the batch read, and the median and the 95th percentile
/// of the batch time, also as ratios to the session without a cache.
///
/// # Errors
///
/// When a field is not an integer, a strategy is not a schedule of the
/// library, a cache state is unknown, or a case lacks the session without a
/// cache or holds other batches for one session than for another.
pub fn arms(input: &str) -> Outcome {
    let mut out = String::new();
    for (group, cases) in parse(input)? {
        title(&mut out, &group);
        out.push_str(
            "| layout | keys per range | degree | ranges | limit | held | hit rate | hit rate, last 10 | pages read | median ms | p95 ms | median / none | p95 / none |\n| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |\n",
        );
        for ((layout, len, degree, ranges), arms) in cases {
            // `parse` has checked that every case has this session.
            let Some(none) = arms.get(&0).map(Arm::figures) else {
                continue;
            };
            for arm in arms.values() {
                let found = arm.figures();
                let rate = |hits: f64| {
                    if arm.limit == 0 {
                        String::new()
                    } else {
                        format!("{hits:.2}")
                    }
                };
                writeln!(
                    out,
                    "| {layout} | {len} | {degree} | {ranges} | {} | {} | {} | {} | {:.0} | {:.3} | {:.3} | {:.2} | {:.2} |",
                    bytes(arm.limit),
                    if arm.limit == 0 {
                        String::new()
                    } else {
                        format!("{} KiB", (arm.held + KIB - 1) / KIB)
                    },
                    rate(found.hits),
                    rate(found.late_hits),
                    found.pages,
                    found.median,
                    found.p95,
                    found.median / none.median,
                    found.p95 / none.p95
                )
                .expect("write to a string");
            }
        }
    }
    source(&mut out, input);
    Ok(out)
}

/// Per schedule, the median batch time of every limit as a ratio to the
/// session without a cache, with the ratio of the 95th percentiles in
/// brackets. Below one, the cache paid for the case.
///
/// # Errors
///
/// As [`arms`].
pub fn break_even(input: &str) -> Outcome {
    let mut out = String::new();
    for (group, cases) in parse(input)? {
        title(&mut out, &group);
        let limits: Vec<i64> = cases
            .values()
            .flat_map(|arms| arms.keys().copied())
            .filter(|&limit| limit > 0)
            .collect::<std::collections::BTreeSet<_>>()
            .into_iter()
            .collect();
        let names: Vec<String> = limits.iter().map(|&limit| bytes(limit)).collect();
        writeln!(
            out,
            "| layout | keys per range | degree | ranges | none ms | {} |\n| --- | ---: | ---: | ---: | ---: |{}",
            names.join(" | "),
            " ---: |".repeat(names.len())
        )
        .expect("write to a string");
        for ((layout, len, degree, ranges), arms) in cases {
            // `parse` has checked that every case has this session.
            let Some(none) = arms.get(&0).map(Arm::figures) else {
                continue;
            };
            write!(
                out,
                "| {layout} | {len} | {degree} | {ranges} | {:.3} |",
                none.median
            )
            .expect("write to a string");
            for limit in &limits {
                let cell = arms.get(limit).map_or_else(String::new, |arm| {
                    let found = arm.figures();
                    format!(
                        " {:.2} ({:.2})",
                        found.median / none.median,
                        found.p95 / none.p95
                    )
                });
                out.push_str(&cell);
                out.push_str(" |");
            }
            out.push('\n');
        }
    }
    Ok(out)
}

/// The trials of one of the [`QUARTERS`] of an arm's batches, in order.
fn quarter(arm: &Arm, part: usize) -> Vec<&Trial> {
    let mut trials: Vec<&Trial> = arm.trials.iter().collect();
    trials.sort_by_key(|trial| trial.round);
    let batches = trials.len();
    trials[part * batches / QUARTERS..(part + 1) * batches / QUARTERS].to_vec()
}

/// The batches of every case in four quarters. Per limit: the most the
/// cache held, the first batch after which it held 98 % of that, and per
/// quarter the hit rate and the median batch time as a ratio to the session
/// without a cache over the same batches.
///
/// A cache that reaches its most only near the end had not filled. One that
/// has reached its limit turns its pages over and is steady from then on.
///
/// # Errors
///
/// As [`arms`].
pub fn steady(input: &str) -> Outcome {
    let mut out = String::new();
    for (group, cases) in parse(input)? {
        title(&mut out, &group);
        out.push_str("| keys per range | ranges | limit | held | filled by batch |");
        for part in 1..=QUARTERS {
            write!(out, " hit rate, Q{part} | ratio, Q{part} |").expect("write to a string");
        }
        out.push_str("\n| ---: | ---: | ---: | ---: | ---: |");
        out.push_str(&" ---: | ---: |".repeat(QUARTERS));
        out.push('\n');
        for ((_, len, _, ranges), arms) in cases {
            // `parse` has checked that every case has this session.
            let Some(none) = arms.get(&0) else {
                continue;
            };
            for arm in arms.values().filter(|arm| arm.limit > 0) {
                let mut trials: Vec<&Trial> = arm.trials.iter().collect();
                trials.sort_by_key(|trial| trial.round);
                let filled = trials
                    .iter()
                    .position(|trial| trial.held * 100 >= arm.held * 98)
                    .map_or(trials.len(), |at| at + 1);
                write!(
                    out,
                    "| {len} | {ranges} | {} | {} KiB | {filled} of {} |",
                    bytes(arm.limit),
                    (arm.held + KIB - 1) / KIB,
                    trials.len()
                )
                .expect("write to a string");
                for part in 0..QUARTERS {
                    let (with, without) = (quarter(arm, part), quarter(none, part));
                    write!(
                        out,
                        " {:.2} | {:.2} |",
                        Arm::hits(&with),
                        median(with.iter().map(|trial| trial.ms))
                            / median(without.iter().map(|trial| trial.ms))
                    )
                    .expect("write to a string");
                }
                out.push('\n');
            }
        }
    }
    source(&mut out, input);
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    const HEADER: &str = "value_bytes,store_bytes,session,cache_limit,cache,round,layout,len,degree,ranges,rows,distinct,strategy,ns,pages_read,cached_pages,cached_bytes,scans,admitted,levels\n";

    /// Twenty batches of one case: without a cache at 2 ms, and with a cache
    /// of 4 KiB that takes 1 ms, admits every branch in the first ten batches
    /// and none afterwards. The last batch of both is slow.
    fn input() -> String {
        let mut text = HEADER.to_owned();
        for round in 0..20 {
            let slow = if round == 19 { 8 } else { 0 };
            let admitted = if round < 10 { 12 } else { 0 };
            writeln!(
                text,
                "8,1048576,kept-none,0,cold,{round},dense,16,1,4,64,64,api-given,{}000000,30,0,0,4,0,3",
                2 + slow
            )
            .unwrap();
            writeln!(
                text,
                "8,1048576,kept-4k,4096,cold,{round},dense,16,1,4,64,64,cached-given,{}000000,20,9,3000,4,{admitted},3",
                1 + slow
            )
            .unwrap();
        }
        text
    }

    #[test]
    fn arms_report_hit_rates_and_ratios() {
        let report = arms(&input()).unwrap();
        let lines: Vec<&str> = report.lines().collect();
        assert_eq!(
            lines[0],
            "Values of 8 bytes, page cache cold, schedule given"
        );
        assert_eq!(
            lines[4],
            "| dense | 16 | 1 | 4 | none |  |  |  | 30 | 2.000 | 2.000 | 1.00 | 1.00 |"
        );
        // Twelve of twelve branches admitted in half of the batches: half of
        // all lookups hit, and all of the last ten.
        assert_eq!(
            lines[5],
            "| dense | 16 | 1 | 4 | 4 KiB | 3 KiB | 0.50 | 1.00 | 20 | 1.000 | 1.000 | 0.50 | 0.50 |"
        );
        assert_eq!(
            lines[7],
            "Hit rates: derived from the admissions; the run did not count the probes."
        );
        assert_eq!(lines.len(), 8);
    }

    /// [`input`] with the probes the session counted: twelve a batch, of
    /// which the cache had three in the first ten batches and all later.
    fn counted() -> String {
        let mut text = String::new();
        for (at, line) in input().lines().enumerate() {
            let tail = if at == 0 {
                ",hits,misses"
            } else if line.contains("kept-none") {
                ",0,0"
            } else if (at - 1) / 2 < 10 {
                ",3,9"
            } else {
                ",12,0"
            };
            writeln!(text, "{line}{tail}").unwrap();
        }
        text
    }

    #[test]
    fn counted_probes_replace_the_derived_rate() {
        let report = arms(&counted()).unwrap();
        let lines: Vec<&str> = report.lines().collect();
        // 150 of 240 probes hit; the admissions alone said half.
        assert_eq!(
            lines[5],
            "| dense | 16 | 1 | 4 | 4 KiB | 3 KiB | 0.62 | 1.00 | 20 | 1.000 | 1.000 | 0.50 | 0.50 |"
        );
        assert_eq!(lines[7], "Hit rates: counted by the session.");
        let both = hit_rates(&counted()).unwrap();
        let lines: Vec<&str> = both.lines().collect();
        assert_eq!(
            lines[4],
            "| dense | 16 | 1 | 4 | 4 KiB | 0.625 | 0.500 | +0.125 |"
        );
        assert_eq!(lines[6], "Largest difference: 0.125");
        assert!(hit_rates(&input()).is_err());
    }

    #[test]
    fn steady_reports_the_quarters_of_a_case() {
        let report = steady(&input()).unwrap();
        let lines: Vec<&str> = report.lines().collect();
        // The cache held the same from the first batch; it missed every
        // branch in the first two quarters and none afterwards.
        assert_eq!(
            lines[4],
            "| 16 | 4 | 4 KiB | 3 KiB | 1 of 20 | 0.00 | 0.50 | 0.00 | 0.50 | 1.00 | 0.50 | 1.00 | 0.50 |"
        );
        assert_eq!(lines.len(), 7);
    }

    #[test]
    fn break_even_compares_every_limit_with_no_cache() {
        let report = break_even(&input()).unwrap();
        let lines: Vec<&str> = report.lines().collect();
        assert_eq!(
            lines[2],
            "| layout | keys per range | degree | ranges | none ms | 4 KiB |"
        );
        assert_eq!(lines[4], "| dense | 16 | 1 | 4 | 2.000 | 0.50 (0.50) |");
    }

    #[test]
    fn incomplete_runs_are_rejected() {
        assert!(arms(HEADER).is_err());
        let text = input();
        let uncached: String = text
            .lines()
            .filter(|line| !line.contains("kept-none"))
            .fold(String::new(), |text, line| text + line + "\n");
        assert!(arms(&uncached).unwrap_err().contains("without a cache"));
        let short = text.replacen("kept-4k,4096,cold,7,", "kept-4k,4096,cold,70,", 1);
        assert!(arms(&short).unwrap_err().contains("same batches"));
        let mixed = text.replacen("api-given", "each", 1);
        assert!(arms(&mixed).unwrap_err().contains("not a schedule"));
        let wrong = text.replacen(
            "kept-none,0,cold,0,dense,16,1,4,64,64,api-given",
            "kept-none,0,cold,0,dense,16,1,4,64,64,cached-given",
            1,
        );
        assert!(arms(&wrong).unwrap_err().contains("limit of 0"));
    }
}
