//! The `concurrency_contract` example: throughput, latency percentiles and
//! retries of each contract with one client, with four clients on separate
//! keys and with four clients on shared keys.
//!
//! Input rows, without a header: trial, clients, whether keys are shared,
//! contract number, elapsed seconds of the trial, its retries, and the
//! latency of one operation in nanoseconds. Trial columns repeat on every
//! row of the trial.
use super::{CONTRACTS, Distribution, Entry, Outcome, integer, millis, number, rate, records};
use crate::cast;
use crate::stats::median;
use persist_collections::group_by;
use std::{collections::BTreeMap, fmt::Write};

pub const ENTRY: Entry = Entry {
    name: "contracts",
    usage: "< concurrency_contract.csv",
    run: |input, _| summarize(input),
};

/// Clients and whether they share keys, in report order.
const CASES: [(i64, &str); 3] = [(1, "false"), (4, "false"), (4, "true")];
/// Operations in one trial, and trials per case and contract.
const OPERATIONS: usize = 128;
const TRIALS: i64 = 8;
const P95: f64 = 0.95;
const P99: f64 = 0.99;

struct Sample {
    trial: i64,
    /// Operations per second and retries of the whole trial.
    rate: f64,
    retries: i64,
    millis: f64,
}

/// Clients, shared-key flag and contract number.
type Case = (i64, String, i64);

fn sample(fields: [String; 7]) -> Result<(Case, Sample), String> {
    let [trial, clients, shared, contract, elapsed, retries, latency] = fields;
    let sample = Sample {
        trial: integer(&trial)?,
        rate: rate(OPERATIONS as f64, number(&elapsed)?)?,
        retries: integer(&retries)?,
        millis: millis(&latency)?,
    };
    Ok(((integer(&clients)?, shared, integer(&contract)?), sample))
}

fn keys(clients: i64, shared: &str) -> &'static str {
    match (shared, clients) {
        ("true", _) => "shared",
        (_, 4) => "partitioned",
        _ => "sequential",
    }
}

/// The Markdown report of the contract comparison, from its CSV without a header.
///
/// # Errors
///
/// When a record has the wrong number of fields or text for a number, or a group does not hold
/// every operation of every trial.
pub fn summarize(input: &str) -> Outcome {
    let samples = records(input)?
        .into_iter()
        .map(sample)
        .collect::<Result<Vec<_>, _>>()?;
    let cases = group_by(samples, |(case, _)| case.clone());
    let mut out = String::from(
        "|Clients|Keys|Contract|Ops/s (median)|p50 ms|p95 ms|p99 ms|Retries / 1,024|\n|---:|---|---|---:|---:|---:|---:|---:|\n",
    );
    for (clients, shared) in CASES {
        for (contract, label) in CONTRACTS.into_iter().enumerate() {
            let wanted = (clients, shared.to_owned(), cast::to_i64(contract));
            let members = cases
                .iter()
                .find(|(case, _)| **case == wanted)
                .map_or(&[][..], |(_, members)| members);
            // The last row of a trial speaks for the trial.
            let trials: BTreeMap<i64, (f64, i64)> = members
                .iter()
                .map(|(_, s)| (s.trial, (s.rate, s.retries)))
                .collect();
            let expected = OPERATIONS * cast::to_usize(TRIALS);
            if members.len() != expected || !trials.keys().copied().eq(0..TRIALS) {
                return Err(format!(
                    "{clients} clients, shared {shared}, {label}: expected {expected} operations in trials 0 to {}",
                    TRIALS - 1
                ));
            }
            let times = Distribution::of(members.iter().map(|(_, s)| s.millis));
            let retries: i64 = trials.values().map(|t| t.1).sum();
            writeln!(
                out,
                "|{clients}|{}|{label}|{:.0}|{:.2}|{:.2}|{:.2}|{retries}|",
                keys(clients, shared),
                median(trials.values().map(|t| t.0)),
                median(times.values().iter().copied()),
                times.at(P95),
                times.at(P99),
            )
            .expect("write to a string");
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A complete run in which every number depends on the case.
    fn run() -> String {
        let mut text = String::new();
        for (c, (clients, shared)) in CASES.into_iter().enumerate() {
            for contract in 0..4 {
                for trial in 0..TRIALS {
                    for op in 0..cast::to_i64(OPERATIONS) {
                        let elapsed = 0.5 + c as f64 + contract as f64 / 4.0 + trial as f64 / 64.0;
                        let latency = 1_000_000 + 1000 * (op + 128 * trial) + 100_000 * contract;
                        writeln!(
                            text,
                            "{trial},{clients},{shared},{contract},{elapsed},{},{latency}",
                            trial % 3
                        )
                        .expect("write to a string");
                    }
                }
            }
        }
        text
    }

    #[test]
    fn reports_each_case_and_contract() {
        let report = summarize(&run()).unwrap();
        let lines: Vec<&str> = report.lines().collect();
        assert_eq!(lines.len(), 14);
        // Median elapsed 0.5 + 3.5/64; times 1.000 to 2.023 ms in steps of 1 µs.
        assert_eq!(lines[2], "|1|sequential|Owner|231|1.51|1.97|2.01|7|");
        assert_eq!(lines[13], "|4|shared|MVCC|39|1.81|2.27|2.31|7|");
    }

    #[test]
    fn rejects_incomplete_runs() {
        let text = run();
        let short = text.rsplit_once("\n7,").unwrap().0;
        assert!(summarize(short).is_err());
        assert!(summarize("1,2,3\n").is_err());
        assert!(summarize(&text.replacen("0.5,", "0,", 1)).is_err());
    }
}
