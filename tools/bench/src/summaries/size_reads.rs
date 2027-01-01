//! Screen paired point-read runs against a target rate and a target 99th
//! percentile, per read plan and memory cap. It counts the measured runs
//! that met both targets at once and estimates the traffic at the target
//! rate from the bytes read per lookup. It does not predict SSD latency.
//!
//! The input is the CSV of the memory-cap experiments, with a header. Every
//! trial must have run the same trace under every plan and cap, so that the
//! groups are comparable run by run.
use super::{Entry, number};
use crate::{
    pyfmt::{general, grouped},
    stats::{largest, median, smallest},
    table::{Row, Table},
};
use persist_collections::group_by;
use std::fmt::Write;

pub const ENTRY: Entry = Entry {
    name: "size-reads",
    usage: "--qps <reads/s> --p99-us <µs> [--phase 1|2] < runs.csv",
    run: |input, arguments| {
        let targets = Targets::parse(arguments)?;
        let result = screen(
            &Table::parse(input),
            targets.qps,
            targets.p99_us,
            targets.phase,
        )?;
        Ok(report(&targets, &result))
    },
};

pub const MIB: i64 = 1 << 20;
const NS_PER_S: f64 = 1e9;
const NS_PER_US: f64 = 1e3;
/// A process runs its trace twice; the second pass is screened by default.
const PHASES: [i64; 2] = [1, 2];
const DEFAULT_PHASE: i64 = 2;

/// A finite number above zero.
///
/// # Errors
///
/// When the text is not such a number.
pub fn positive(text: &str) -> Result<f64, String> {
    let value = number(text)?;
    if !value.is_finite() || value <= 0.0 {
        return Err("expected a finite positive number".into());
    }
    Ok(value)
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Targets {
    pub qps: f64,
    pub p99_us: f64,
    pub phase: i64,
}

impl Targets {
    /// Read `--qps`, `--p99-us` and `--phase`, each as `--name value` or
    /// `--name=value`. The two targets are required.
    ///
    /// # Errors
    ///
    /// On an unknown option, a missing or malformed value, or a missing target.
    pub fn parse(arguments: &[String]) -> Result<Self, String> {
        let (mut qps, mut p99_us, mut phase) = (None, None, DEFAULT_PHASE);
        let mut rest = arguments.iter();
        while let Some(argument) = rest.next() {
            let (name, inline) = match argument.split_once('=') {
                Some((name, value)) => (name, Some(value)),
                None => (argument.as_str(), None),
            };
            let value = match inline {
                Some(value) => value,
                None => rest.next().ok_or_else(|| format!("{name} needs a value"))?,
            };
            let invalid = |e: String| format!("{name} {value:?}: {e}");
            match name {
                "--qps" => qps = Some(positive(value).map_err(invalid)?),
                "--p99-us" => p99_us = Some(positive(value).map_err(invalid)?),
                "--phase" => {
                    phase = value
                        .parse()
                        .ok()
                        .filter(|phase| PHASES.contains(phase))
                        .ok_or_else(|| invalid("expected 1 or 2".into()))?;
                }
                _ => return Err(format!("unknown argument {name:?}")),
            }
        }
        Ok(Self {
            qps: qps.ok_or("--qps is required")?,
            p99_us: p99_us.ok_or("--p99-us is required")?,
            phase,
        })
    }
}

/// One measured pass that passed the checks.
struct Run<'a> {
    /// The plan, with the key layout after a slash when the table has one.
    name: String,
    cap: i64,
    trial: i64,
    /// What identifies the trace: lookups and the seed of the second pass.
    /// A seed uses all 64 bits, so it is held wider than a measured count.
    trace: (i64, i128),
    /// The layout and the digest of its trace, when the table has layouts.
    digest: Option<(&'a str, &'a str)>,
    rate: f64,
    tail_us: f64,
    /// Bytes read per lookup.
    volume: f64,
    /// Whether the memory cap was hit at least once.
    capped: bool,
}

/// A column that may be missing from the table or empty in a row.
fn optional<'a>(table: &Table, row: &Row<'a>, column: &str) -> Option<&'a str> {
    let present = table.header.iter().any(|name| name == column);
    present
        .then(|| row.get(column))
        .filter(|text| !text.is_empty())
}

fn run<'a>(table: &Table, row: &Row<'a>) -> Result<Run<'a>, String> {
    let [count, elapsed, tail, volume] =
        ["count", "read_ns", "p99_ns", "io_bytes"].map(|column| row.int(column));
    let cap = row.int("cap_bytes");
    if count.min(elapsed).min(cap) <= 0
        || tail.min(volume) < 0
        || row.int("oom_kill") != 0
        || row.int("resident_before") != 0
        || optional(table, row, "batch_size").is_some()
    {
        return Err("expected successful cold-start unbatched point-read profiles".into());
    }
    let layout = optional(table, row, "layout");
    let digest = match layout {
        None => None,
        Some(layout) => Some((
            layout,
            optional(table, row, "trace_sha256").ok_or("missing or inconsistent trace digest")?,
        )),
    };
    let seed = row.get("second_seed");
    let seed = seed
        .trim()
        .parse()
        .map_err(|_| format!("{seed:?} is not a seed"))?;
    Ok(Run {
        name: match layout {
            Some(layout) => format!("{}/{layout}", row.get("plan")),
            None => row.get("plan").to_owned(),
        },
        cap,
        trial: row.int("round"),
        trace: (count, seed),
        digest,
        rate: count as f64 * NS_PER_S / elapsed as f64,
        tail_us: tail as f64 / NS_PER_US,
        volume: volume as f64 / count as f64,
        capped: row.int("max_events") > 0,
    })
}

/// Whether every member gives the same value.
fn agree<T, V: PartialEq>(members: &[T], value: impl Fn(&T) -> V) -> bool {
    members
        .iter()
        .all(|member| value(member) == value(&members[0]))
}

/// What the runs of one plan and cap show against the targets.
#[derive(Clone, Debug, PartialEq)]
pub struct Screened {
    pub plan: String,
    pub cap_mib: f64,
    /// Runs that met the rate and the percentile at once.
    pub matches: usize,
    pub runs: usize,
    /// Runs that hit the memory cap.
    pub capped: usize,
    pub median_rate: f64,
    /// Lowest and highest observed 99th percentile, µs.
    pub tails: (f64, f64),
    /// Lowest, median and highest MiB/s at the target rate.
    pub traffic: (f64, f64, f64),
}

/// Screen the rows of one pass. Groups come in order of plan and cap.
///
/// # Errors
///
/// When the traces of the groups do not pair up, a trial is repeated, or a group has no data.
pub fn screen(table: &Table, qps: f64, p99_us: f64, phase: i64) -> Result<Vec<Screened>, String> {
    let runs = table
        .rows()
        .filter(|row| row.int("pass") == phase)
        .map(|row| run(table, &row))
        .collect::<Result<Vec<_>, _>>()?;
    let by_layout = group_by(runs.iter().filter(|r| r.digest.is_some()), |r| {
        (r.trial, r.digest.map(|d| d.0))
    });
    if !by_layout
        .iter()
        .all(|(_, members)| agree(members, |r| r.digest))
    {
        return Err("missing or inconsistent trace digest".into());
    }
    let trials = group_by(runs.iter(), |r| r.trial);
    let groups = group_by(runs.iter(), |r| (r.name.clone(), r.cap));
    // A trial appears at most once in a group, so a group with as many runs
    // as there are trials covers them all.
    let once = |members: &[&Run<'_>]| {
        group_by(members.iter(), |r| r.trial).counts().len() == members.len()
    };
    if !trials
        .iter()
        .all(|(_, members)| agree(members, |r| r.trace))
        || !groups.iter().all(|(_, members)| once(members))
    {
        return Err("unpaired traces or duplicate trials".into());
    }
    let covered = trials.counts().len();
    if covered == 0 || groups.iter().any(|(_, members)| members.len() != covered) {
        return Err("no data or inconsistent trial coverage".into());
    }
    Ok(groups
        .iter()
        .map(|((plan, cap), members)| {
            let traffic = || members.iter().map(|r| r.volume * qps / MIB as f64);
            let tails = || members.iter().map(|r| r.tail_us);
            Screened {
                plan: plan.clone(),
                cap_mib: *cap as f64 / MIB as f64,
                matches: members
                    .iter()
                    .filter(|r| r.rate >= qps && r.tail_us <= p99_us)
                    .count(),
                runs: members.len(),
                capped: members.iter().filter(|r| r.capped).count(),
                median_rate: median(members.iter().map(|r| r.rate)),
                tails: (smallest(tails()), largest(tails())),
                traffic: (smallest(traffic()), median(traffic()), largest(traffic())),
            }
        })
        .collect())
}

pub fn report(targets: &Targets, result: &[Screened]) -> String {
    let mut out = format!(
        "Pass {} · target {} reads/s and p99 <= {} µs\n|Plan|Cap MiB|Runs meeting both|Cap events (runs)|Median reads/s|Observed p99 µs range|Estimated guest MiB/s at target (median, range)|\n|---|---:|---:|---:|---:|---:|---:|\n",
        targets.phase,
        general(targets.qps),
        general(targets.p99_us)
    );
    for s in result {
        writeln!(
            out,
            "|{}|{}|{}/{n}|{}/{n}|{}|{:.1}–{:.1}|{:.2} ({:.2}–{:.2})|",
            s.plan,
            general(s.cap_mib),
            s.matches,
            s.capped,
            grouped(s.median_rate, 0),
            s.tails.0,
            s.tails.1,
            s.traffic.1,
            s.traffic.0,
            s.traffic.2,
            n = s.runs,
        )
        .expect("write to a string");
    }
    out.push_str(
        "\nCaps include the process and Linux file cache. Matches count measured runs.\nTraffic assumes unchanged bytes/read. Physical SSD IOPS and future p99 are unknown.\n",
    );
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Columns of a test table and the values of an ordinary successful row.
    const COLUMNS: [(&str, &str); 14] = [
        ("plan", "test"),
        ("cap_bytes", "67108864"),
        ("round", ""),
        ("count", "100"),
        ("read_ns", "10000000"),
        ("p99_ns", "250000"),
        ("io_bytes", "409600"),
        ("max_events", "0"),
        ("oom_kill", "0"),
        ("resident_before", "0"),
        ("second_seed", ""),
        ("pass", "2"),
        ("layout", ""),
        ("trace_sha256", ""),
    ];

    /// A row of trial `trial` with some fields replaced. The trial number is
    /// also the seed unless the seed is replaced.
    fn row(trial: i64, fields: &[(&str, &str)]) -> Vec<String> {
        COLUMNS
            .iter()
            .map(|(column, default)| {
                let replaced = fields.iter().find(|(name, _)| name == column);
                match (replaced, *column) {
                    (Some((_, value)), _) => (*value).to_owned(),
                    (None, "round" | "second_seed") => trial.to_string(),
                    (None, _) => (*default).to_owned(),
                }
            })
            .collect()
    }

    fn table(rows: &[Vec<String>]) -> Table {
        Table {
            header: COLUMNS.iter().map(|c| c.0.to_owned()).collect(),
            rows: rows.to_vec(),
        }
    }

    /// The same table with a `batch_size` column filled in the first row.
    fn batched(rows: &[Vec<String>]) -> Table {
        let mut table = table(rows);
        table.header.push("batch_size".into());
        for (i, row) in table.rows.iter_mut().enumerate() {
            row.push(if i == 0 { "32".into() } else { String::new() });
        }
        table
    }

    #[test]
    fn same_run_thresholds_and_units() {
        let rows = [
            row(1, &[]),
            row(2, &[("p99_ns", "251000"), ("max_events", "19")]),
            row(3, &[("read_ns", "11000000")]),
        ];
        assert_eq!(
            screen(&table(&rows), 10000.0, 250.0, 2).unwrap(),
            [Screened {
                plan: "test".into(),
                cap_mib: 64.0,
                matches: 1,
                runs: 3,
                capped: 1,
                median_rate: 10000.0,
                tails: (250.0, 251.0),
                traffic: (39.0625, 39.0625, 39.0625),
            }]
        );
    }

    #[test]
    fn reject_bad_samples() {
        let other = ("plan", "other");
        let cases = [
            table(&[]),
            table(&[row(1, &[]), row(1, &[])]),
            table(&[row(1, &[("oom_kill", "1")])]),
            batched(&[row(1, &[])]),
            table(&[row(1, &[]), row(1, &[other, ("second_seed", "7")])]),
            table(&[row(1, &[]), row(2, &[]), row(1, &[other])]),
            table(&[row(1, &[("resident_before", "1")])]),
        ];
        for (i, case) in cases.iter().enumerate() {
            assert!(screen(case, 1.0, 1.0, 2).is_err(), "case {i}");
        }
        // An empty batch size is an unbatched run.
        assert!(screen(&batched(&[row(1, &[("batch_size", "")])]), 1.0, 1.0, 2).is_err());
        assert!(screen(&batched(&[row(1, &[]), row(2, &[])]), 1.0, 1.0, 2).is_err());
    }

    #[test]
    fn invalid_target() {
        for text in ["0", "-1", "nan", "inf"] {
            assert!(positive(text).is_err(), "{text}");
        }
        assert_eq!(positive("2.5"), Ok(2.5));
    }

    #[test]
    fn locality_arms_are_separate_and_paired() {
        let first = row(1, &[("layout", "clustered"), ("trace_sha256", "a")]);
        let second = row(1, &[("layout", "scattered"), ("trace_sha256", "b")]);
        let estimates = screen(&table(&[first.clone(), second]), 10000.0, 250.0, 2).unwrap();
        let plans: Vec<&str> = estimates.iter().map(|s| s.plan.as_str()).collect();
        assert_eq!(plans, ["test/clustered", "test/scattered"]);
        let clash = row(
            1,
            &[
                ("plan", "other"),
                ("layout", "clustered"),
                ("trace_sha256", "x"),
            ],
        );
        assert!(screen(&table(&[first, clash]), 10000.0, 250.0, 2).is_err());
    }

    #[test]
    fn other_passes_are_ignored_and_arguments_are_checked() {
        let rows = [row(1, &[]), row(1, &[("pass", "1"), ("oom_kill", "1")])];
        assert_eq!(screen(&table(&rows), 1.0, 1.0, 2).unwrap().len(), 1);
        let wide = [row(1, &[("second_seed", "18446744073709551615")])];
        assert_eq!(screen(&table(&wide), 1.0, 1.0, 2).unwrap().len(), 1);
        assert!(screen(&table(&rows), 1.0, 1.0, 1).is_err());
        let words = |text: &str| text.split(' ').map(str::to_owned).collect::<Vec<_>>();
        assert_eq!(
            Targets::parse(&words("--qps 10000 --p99-us=300")),
            Ok(Targets {
                qps: 10000.0,
                p99_us: 300.0,
                phase: 2
            })
        );
        assert_eq!(
            Targets::parse(&words("--phase 1 --qps 1 --p99-us 2"))
                .unwrap()
                .phase,
            1
        );
        for bad in [
            "--qps 1",
            "--qps 0 --p99-us 1",
            "--qps 1 --p99-us 1 --phase 3",
            "--qps",
            "x.csv",
        ] {
            assert!(Targets::parse(&words(bad)).is_err(), "{bad}");
        }
    }

    #[test]
    fn report_text() {
        let targets = Targets {
            qps: 10000.0,
            p99_us: 250.5,
            phase: 2,
        };
        let screened = Screened {
            plan: "test".into(),
            cap_mib: 64.0,
            matches: 1,
            runs: 3,
            capped: 1,
            median_rate: 10000.0,
            tails: (250.0, 251.0),
            traffic: (39.0625, 39.0625, 39.0625),
        };
        let text = report(&targets, &[screened]);
        assert!(text.starts_with("Pass 2 · target 10000 reads/s and p99 <= 250.5 µs\n|Plan|"));
        assert!(
            text.contains("\n|test|64|1/3|1/3|10,000|250.0–251.0|39.06 (39.06–39.06)|\n\nCaps ")
        );
    }
}
