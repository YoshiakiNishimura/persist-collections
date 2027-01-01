//! Read latency by distance from a log rotation, from a recorded point-mix
//! run. This runs nothing: it reads the CSV that `point-mix` wrote in mode
//! `prime`, `inherit` or `mapping` and prints Markdown table rows.
//!
//! For each width and engine, and for each round, the reads of the second
//! and third epoch are split into those of the first four steps after a
//! rotation and the later ones. The first read of a step returns the key
//! just written and is left out. Per round the p50, p99 and p99.9 are taken
//! in microseconds; the table shows their medians over the rounds. The
//! reference engine has no rotations: the same step boundaries are applied
//! to it as a control.
use super::{
    Entry,
    points::{Phase, phases, rotated_fully, writes},
    report::{broken, ensure, int},
    usage,
};
use crate::cast;
use crate::{
    stats::{median, nearest_rank},
    table::{Row, Table},
    workload::{STEPS, mixed_keys},
};
use persist_collections::group_by;
use std::fmt::Write as _;
use std::{collections::BTreeMap, io};

pub const ENTRY: Entry = Entry {
    name: "point-rotation",
    usage: "<point-mix.csv>  (Markdown rows on standard output)",
    run,
};

/// The widths with enough reads per step for tail quantiles.
const WIDTHS: [usize; 2] = [19, 99];
/// The rounds of a point-mix run: two cycles of its six arms.
const ROUNDS: u64 = 12;
/// The engine without rotations, used as the control.
const CONTROL: &str = "redb";
/// Steps after a rotation that count as close to it.
const NEAR_STEPS: usize = 4;
/// The first epoch whose reads are used: before the second rotation the
/// store has not yet been through a full cycle.
const FIRST_EPOCH: usize = 2;
/// Quantiles as parts per thousand: p50, p99 and p99.9.
const QUANTILES: [usize; 3] = [500, 990, 999];
const PER_MILLE: usize = 1000;
/// Nanoseconds per microsecond, the unit of the table.
const NS_PER_US: f64 = 1000.0;
/// The two classes of steps, in the order they are printed.
const NEAR: &str = "first4";
const FAR: &str = "later";

type Samples<'a> = BTreeMap<(String, usize, u64), Vec<Row<'a>>>;

fn class(phase: Phase) -> Option<&'static str> {
    (phase.epoch >= FIRST_EPOCH).then_some(if phase.age <= NEAR_STEPS { NEAR } else { FAR })
}

/// The three quantiles of some read times, in microseconds.
#[expect(
    clippy::cast_precision_loss,
    reason = "a latency in nanoseconds is reported in microseconds"
)]
fn quantiles(times: &[i64]) -> [f64; 3] {
    let mut ascending = times.to_vec();
    ascending.sort_unstable();
    QUANTILES.map(|q| nearest_rank(&ascending, q, PER_MILLE) as f64 / NS_PER_US)
}

/// The reads of one round by class: the recorded reads of each step, minus
/// the readback, appended to the class of the step.
fn round_times(rows: &[Row<'_>], seen: &[Phase]) -> io::Result<[Vec<i64>; 2]> {
    let mut times = [Vec::new(), Vec::new()];
    for (row, phase) in rows.iter().zip(seen) {
        let Some(name) = class(*phase) else { continue };
        let reads = row.get("points_ns").split_whitespace().skip(1).map(int);
        let reads = reads.collect::<io::Result<Vec<i64>>>()?;
        times[usize::from(name == FAR)].extend(reads);
    }
    Ok(times)
}

/// The Markdown rows for a recorded run.
///
/// # Errors
///
/// When the table is not one complete run. The message names the first difference.
pub fn summarize(table: &Table) -> io::Result<String> {
    let samples: Samples<'_> = group_by(table.rows(), |row| {
        (
            row.get("engine").to_owned(),
            cast::to_usize(row.int("width")),
            cast::to_u64(row.int("round")),
        )
    })
    .into_groups()
    .collect();
    let recorded =
        |engine: &str, width: usize| samples.contains_key(&(engine.to_owned(), width, 1));
    let mut out = String::new();
    for width in WIDTHS {
        // The strongest configuration in the file for each of the two places
        // point-mix gives to this library, then the control.
        let engines = [
            if recorded("inherit", width) {
                "inherit"
            } else {
                "move"
            },
            if recorded("mapping", width) {
                "mapping"
            } else {
                "prime"
            },
            CONTROL,
        ];
        for engine in engines {
            let mut per_round: [Vec<[f64; 3]>; 2] = [Vec::new(), Vec::new()];
            for seed in 0..ROUNDS {
                let key = (engine.to_owned(), width, seed + 1);
                let rows = samples.get(&key).map_or(&[][..], Vec::as_slice);
                ensure(rows.len() == STEPS, || {
                    format!("{key:?} has {} rows, expected {STEPS}", rows.len())
                })?;
                let seen = phases(writes(&mixed_keys(seed, width), width));
                rotated_fully(&seen)?;
                for (class, times) in round_times(rows, &seen)?.iter().enumerate() {
                    if !times.is_empty() {
                        per_round[class].push(quantiles(times));
                    }
                }
            }
            for (name, rounds) in [NEAR, FAR].iter().zip(&per_round) {
                if rounds.is_empty() {
                    continue;
                }
                let cells = [0, 1, 2]
                    .map(|q| format!("{:.2}", median(rounds.iter().map(|round| round[q]))));
                writeln!(out, "|{width} / {engine} / {name}|{}|", cells.join("|"))
                    .expect("write to a string");
            }
        }
    }
    Ok(out)
}

fn run(args: &[String]) -> io::Result<()> {
    let [input] = args else {
        return Err(usage(&ENTRY));
    };
    let table = Table::read(input).map_err(|e| broken(format!("{input}: {e}")))?;
    print!("{}", summarize(&table)?);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::table::line;

    /// A recorded run in which every read near a rotation takes `near` ns
    /// and every other read `far` ns.
    fn recorded(engines: &[&str], near: i64, far: i64) -> Table {
        let mut text = String::from("round,width,engine,points_ns\n");
        for width in WIDTHS {
            for seed in 0..ROUNDS {
                let seen = phases(writes(&mixed_keys(seed, width), width));
                for engine in engines {
                    for phase in &seen {
                        let time = if phase.epoch >= 1 && phase.age <= 4 {
                            near
                        } else {
                            far
                        };
                        let reads = vec![time.to_string(); width].join(" ");
                        text.push_str(&line(&[
                            (seed + 1).to_string(),
                            width.to_string(),
                            engine.to_string(),
                            reads,
                        ]));
                    }
                }
            }
        }
        Table::parse(&text)
    }

    #[test]
    fn separates_reads_near_a_rotation() {
        let table = recorded(&["prime", "move", "redb"], 9000, 1500);
        let text = summarize(&table).unwrap();
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(lines.len(), 2 * 3 * 2);
        assert_eq!(lines[0], "|19 / move / first4|9.00|9.00|9.00|");
        assert_eq!(lines[1], "|19 / move / later|1.50|1.50|1.50|");
        assert_eq!(lines[2], "|19 / prime / first4|9.00|9.00|9.00|");
        assert_eq!(lines[11], "|99 / redb / later|1.50|1.50|1.50|");
    }

    #[test]
    fn prefers_the_stronger_configurations_and_needs_all_rounds() {
        let table = recorded(&["mapping", "inherit", "prime", "redb"], 2, 1);
        let text = summarize(&table).unwrap();
        assert!(
            text.contains("|99 / inherit / first4|") && text.contains("|19 / mapping / later|")
        );
        assert!(!text.contains("prime") && !text.contains("move"));
        assert!(summarize(&recorded(&["prime", "redb"], 2, 1)).is_err());
        let mut short = recorded(&["prime", "move", "redb"], 2, 1);
        short.rows.pop();
        assert!(summarize(&short).is_err());
    }

    #[test]
    fn quantiles_use_the_nearest_rank() {
        let times: Vec<i64> = (1..=2000).rev().collect();
        assert_eq!(quantiles(&times), [1.0, 1.98, 1.998]);
        assert_eq!(quantiles(&[7000]), [7.0, 7.0, 7.0]);
    }
}
