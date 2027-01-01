//! The `mixed_contracts` example: a matrix of throughput by client count,
//! share of operations on shared keys and share of reads, one column per
//! contract, followed by throughput ranges and latency percentiles.
//!
//! Input rows, without a header: trial, clients, shared percent, read
//! percent, contract number, elapsed seconds of the trial, its retries,
//! whether the operation was a read, and its latency in nanoseconds.
use super::{CONTRACTS, Distribution, Entry, Outcome, integer, millis, number, rate, records};
use crate::cast;
use crate::{
    pyfmt::grouped,
    stats::{largest, median, smallest},
};
use persist_collections::group_by;
use std::{collections::BTreeMap, fmt::Write};

pub const ENTRY: Entry = Entry {
    name: "mixed-contracts",
    usage: "[--read-heavy] < mixed_contracts.csv",
    run: |input, arguments| {
        let heavy = arguments.iter().any(|a| a == READ_HEAVY);
        summarize(input, if heavy { &HEAVY } else { &BALANCED })
    },
};

const READ_HEAVY: &str = "--read-heavy";

/// A read percentage and the operations one trial runs with it.
type Mix = (i64, usize);
/// The default run: the same trial length at every read share.
const BALANCED: [Mix; 4] = [(0, 160), (50, 160), (90, 160), (100, 160)];
/// The read-heavy run: longer trials at 99% and 100% reads.
const HEAVY: [Mix; 2] = [(99, 1600), (100, 16000)];

const CLIENTS: [i64; 3] = [1, 4, 8];
const SHARED: [i64; 3] = [0, 50, 100];
const TRIALS: i64 = 4;
/// The contract whose column is compared with the best of the others.
const MVCC: usize = 3;
const PERCENTILES: [f64; 3] = [0.50, 0.95, 0.99];

struct Sample {
    trial: i64,
    rate: f64,
    retries: i64,
    read: bool,
    millis: f64,
}

/// Clients, shared percent, read percent and contract number.
type Case = (i64, i64, i64, i64);

fn operations(mixes: &[Mix], reads: i64) -> Result<usize, String> {
    mixes
        .iter()
        .find(|mix| mix.0 == reads)
        .map(|mix| mix.1)
        .ok_or_else(|| format!("no trial length is defined for {reads}% reads"))
}

fn sample(fields: [String; 9], mixes: &[Mix]) -> Result<(Case, Sample), String> {
    let [
        trial,
        clients,
        shared,
        reads,
        contract,
        seconds,
        retries,
        read,
        latency,
    ] = fields;
    let reads = integer(&reads)?;
    let sample = Sample {
        trial: integer(&trial)?,
        rate: rate(operations(mixes, reads)? as f64, number(&seconds)?)?,
        retries: integer(&retries)?,
        read: read == "true",
        millis: millis(&latency)?,
    };
    let case = (
        integer(&clients)?,
        integer(&shared)?,
        reads,
        integer(&contract)?,
    );
    Ok((case, sample))
}

/// What the trials of one case and contract show.
struct Cell {
    /// Operations per second of trials 0 to 3.
    rates: Vec<f64>,
    retries: i64,
    latency: Distribution,
}

/// Check that a case has every trial with the designed length and read share.
fn cell(members: &[(Case, Sample)], reads: i64, length: usize) -> Result<Cell, String> {
    // The last row of a trial speaks for the trial.
    let trials: BTreeMap<i64, (f64, i64)> = members
        .iter()
        .map(|(_, s)| (s.trial, (s.rate, s.retries)))
        .collect();
    let complete = members.len() == cast::to_usize(TRIALS) * length
        && trials.keys().copied().eq(0..TRIALS)
        && group_by(members.iter(), |(_, s)| s.trial)
            .iter()
            .all(|(_, rows)| {
                let observed = rows.iter().filter(|(_, s)| s.read).count();
                rows.len() == length && cast::to_i64(observed) * 100 == cast::to_i64(length) * reads
            });
    if !complete {
        return Err(format!(
            "expected {TRIALS} trials of {length} operations with {reads}% reads"
        ));
    }
    Ok(Cell {
        rates: trials.values().map(|t| t.0).collect(),
        retries: trials.values().map(|t| t.1).sum(),
        latency: Distribution::of(members.iter().map(|(_, s)| s.millis)),
    })
}

/// In how many trials the last contract beat every other one.
fn wins(cells: &[Cell]) -> usize {
    let (mvcc, others) = cells.split_last().expect("one cell per contract");
    (0..mvcc.rates.len())
        .filter(|&i| mvcc.rates[i] > largest(others.iter().map(|c| c.rates[i])))
        .count()
}

/// The Markdown report of the mixed comparison for `mixes`, from its CSV without a header.
///
/// # Errors
///
/// When a record has the wrong number of fields or text for a number, or the number of operations
/// differs from the design.
pub fn summarize(input: &str, mixes: &[Mix]) -> Outcome {
    let samples = records(input)?
        .into_iter()
        .map(|fields| sample(fields, mixes))
        .collect::<Result<Vec<_>, _>>()?;
    let designed: usize = mixes.iter().map(|mix| mix.1).sum::<usize>()
        * (cast::to_usize(TRIALS) * CLIENTS.len() * SHARED.len() * CONTRACTS.len());
    if samples.len() != designed {
        return Err(format!(
            "expected {designed} operations, found {}",
            samples.len()
        ));
    }
    let cases = group_by(samples, |(case, _)| *case);
    let mut out = String::from(
        "|Clients|Shared %|Read %|Owner|External|Internal|MVCC|MVCC vs best other|Wins / 4|Retries|\n|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|\n",
    );
    let mut detail = String::new();
    for clients in CLIENTS {
        for shared in SHARED {
            for &(reads, length) in mixes {
                let cells = (0..cast::to_i64(CONTRACTS.len()))
                    .map(|contract| {
                        let wanted = (clients, shared, reads, contract);
                        let members = cases
                            .iter()
                            .find(|(case, _)| **case == wanted)
                            .map_or(&[][..], |(_, members)| members);
                        cell(members, reads, length).map_err(|e| {
                            format!("{clients} clients, {shared}% shared, contract {contract}: {e}")
                        })
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let medians: Vec<f64> = cells
                    .iter()
                    .map(|c| median(c.rates.iter().copied()))
                    .collect();
                for (name, seen) in CONTRACTS.into_iter().zip(&cells) {
                    let [p50, p95, p99] = PERCENTILES.map(|p| seen.latency.at(p));
                    writeln!(
                        detail,
                        "|{clients}|{shared}|{reads}|{name}|{:.0}–{:.0}|{p50:.3}|{p95:.3}|{p99:.3}|",
                        smallest(seen.rates.iter().copied()),
                        largest(seen.rates.iter().copied()),
                    )
                    .expect("write to a string");
                }
                let ratio = medians[MVCC] / largest(medians[..MVCC].iter().copied());
                let columns: Vec<String> = medians.iter().map(|x| grouped(*x, 0)).collect();
                writeln!(
                    out,
                    "|{clients}|{shared}|{reads}|{}|{ratio:.2}×|{}|{}|",
                    columns.join("|"),
                    wins(&cells),
                    cells[MVCC].retries,
                )
                .expect("write to a string");
            }
        }
    }
    out.push_str(
        "\n<details><summary>Throughput range and end-to-end latency</summary>\n\n|Clients|Shared %|Read %|Contract|Ops/s min–max|p50 ms|p95 ms|p99 ms|\n|---:|---:|---:|---|---:|---:|---:|---:|\n",
    );
    out.push_str(&detail);
    out.push_str("\n</details>\n");
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A complete run with short trials; every number depends on the case.
    const SHORT: [Mix; 2] = [(50, 4), (100, 2)];

    fn run() -> String {
        let mut text = String::new();
        for clients in CLIENTS {
            for shared in SHARED {
                for (reads, length) in SHORT {
                    for contract in 0..4 {
                        for trial in 0..TRIALS {
                            for op in 0..cast::to_i64(length) {
                                let seconds =
                                    0.001 * (1 + clients + contract) as f64 + 0.0001 * trial as f64;
                                let read = reads == 100 || op % 2 == 0;
                                let latency = 1_000_000 + 10_000 * op + 100_000 * trial + shared;
                                writeln!(text,
                                    "{trial},{clients},{shared},{reads},{contract},{seconds},{},{read},{latency}",
                                    contract + trial
                                ).expect("write to a string");
                            }
                        }
                    }
                }
            }
        }
        text
    }

    #[test]
    fn builds_the_matrix_and_the_detail() {
        let report = summarize(&run(), &SHORT).unwrap();
        let lines: Vec<&str> = report.lines().collect();
        // Header, 18 matrix rows, the opening of the detail, 72 detail rows.
        assert_eq!(lines.len(), 2 + 18 + 5 + 72 + 2);
        assert_eq!(lines[2], "|1|0|50|1,861|1,270|964|777|0.42×|0|18|");
        assert_eq!(lines[25], "|1|0|50|Owner|1739–2000|1.130|1.330|1.330|");
        assert!(report.ends_with("|\n\n</details>\n"));
    }

    #[test]
    fn rejects_runs_that_differ_from_the_design() {
        let text = run();
        assert!(summarize(&text, &BALANCED).is_err());
        assert!(summarize(&text.replacen("true", "false", 1), &SHORT).is_err());
        assert!(summarize(text.rsplit_once("\n3,").unwrap().0, &SHORT).is_err());
        assert_eq!(operations(&HEAVY, 99), Ok(1600));
        assert!(operations(&HEAVY, 50).is_err());
    }

    #[test]
    fn a_win_needs_every_other_contract_beaten() {
        let cell = |rates: [f64; 2]| Cell {
            rates: rates.to_vec(),
            retries: 0,
            latency: Distribution::of([1.0]),
        };
        let cells = [
            cell([5.0, 9.0]),
            cell([7.0, 1.0]),
            cell([1.0, 1.0]),
            cell([8.0, 9.0]),
        ];
        assert_eq!(wins(&cells), 1);
    }
}
