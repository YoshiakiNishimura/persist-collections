//! Warming scans in file order against scans that end with the hot band, on
//! one bulk load under a memory cap on a pinned CPU. Uses the `cold` example
//! on Linux with a systemd user manager; `TMPDIR` must be a native
//! filesystem. The store is loaded once and evicted before every probe.
use super::{
    Entry,
    checked::{int, ints, require, split, take},
    confined::{Site, mirrored, ranks, sha256},
    csv, usage,
};
use crate::cast;
use crate::{
    host::{block_bytes, cache::evict, page_bytes},
    platform::{Assignments, ENV, Report},
    process::{Environment, Trial, scratch, scratch_root},
    pyrandom::PyRandom,
    schedule::{permutations, rotated},
    workload::payload,
};
use std::{fs, io, path::Path, time::Duration};

pub const ENTRY: Entry = Entry {
    name: "rotated-warm",
    usage: "<rust-cold> <output.csv> <cpu> <cap-mib> [--learn | --online <correction-bytes> | --reserve <correction-bytes>]",
    run,
};

const HEADER: &str = "round,hot,plan,cap,band,bytes,sha256,warm_ns,pages,missing,low_missing,high_missing,open_ns,open_io,count,read_ns,p99_ns,io_bytes,total_ns";
const LEARN_HEADER: &str = ",training,predicted,sample_ns,prior_hash";
const ONLINE_HEADER: &str = ",extra_bytes,extra_ns,max_ns";
const RESERVE_HEADER: &str = ",minor,major";
/// Traces per comparison.
const SEEDS: u64 = 12;
/// Point reads per pass; a probe makes two passes over one trace.
const PROBES: usize = 4096;
/// Keys of the earlier workload a learning arm is shown.
const HISTORY: usize = 128;
/// Seeds of the probe trace and of the history. The online comparison draws
/// fresh traces so its rows are independent of the learning comparison's.
const TRACE_SEED: u64 = 399;
const ONLINE_TRACE_SEED: u64 = 402;
const HISTORY_SEED: u64 = 10401;
const ONLINE_HISTORY_SEED: u64 = 10402;
/// The scan reads this many filesystem blocks at a time.
const SCRATCH_BLOCKS: u64 = 32;
/// The hot band is one tenth of the page file, as the hot keys are one tenth
/// of the rows of the sorted load.
const BAND_SHARE: u64 = 10;
/// A probe reads a few hundred megabytes at most; two minutes ends a hung one.
const PROBE_LIMIT: Duration = Duration::from_secs(120);

/// Which arms are compared.
#[derive(Clone, Debug, PartialEq)]
pub enum Variant {
    /// A forward scan against a rotated one, hot keys low or high.
    Plain,
    /// Adds an arm that chooses the rotation from an earlier trace, and
    /// traces whose hot side differs from the history's.
    Learn,
    /// Replaces the forward scan by an arm that also corrects a wrong
    /// choice while reading, within a byte budget.
    Online { correction: String },
    /// The online arms on the adversarial trace only, with page-fault
    /// counts and an arm that reclaims the mistaken warm-up.
    Reserve { correction: String },
}

impl Variant {
    fn parse(tail: &[String]) -> Option<Self> {
        match tail {
            [] => Some(Self::Plain),
            [flag] if flag == "--learn" => Some(Self::Learn),
            [flag, correction] if flag == "--online" => Some(Self::Online {
                correction: correction.clone(),
            }),
            [flag, correction] if flag == "--reserve" => Some(Self::Reserve {
                correction: correction.clone(),
            }),
            _ => None,
        }
    }

    fn learns(&self) -> bool {
        *self != Self::Plain
    }

    fn correction(&self) -> Option<&str> {
        match self {
            Self::Online { correction } | Self::Reserve { correction } => Some(correction),
            _ => None,
        }
    }

    fn reserves(&self) -> bool {
        matches!(self, Self::Reserve { .. })
    }

    pub fn header(&self) -> String {
        let mut header = HEADER.to_owned();
        if self.learns() {
            header += LEARN_HEADER;
        }
        if self.correction().is_some() {
            header += ONLINE_HEADER;
        }
        if self.reserves() {
            header += RESERVE_HEADER;
        }
        header
    }
}

/// One probe: the trace seed, which side of the key space is hot (for the
/// history and the probe when they differ, as `history-probe`), and the arm.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Job {
    pub seed: u64,
    pub side: &'static str,
    pub mode: &'static str,
}

/// Sides alternate their order by seed and arms visit every position: two
/// arms swap every second seed, three arms cycle through all six orders,
/// four arms rotate and reverse.
pub fn schedule(variant: &Variant) -> Vec<Job> {
    let mut jobs = Vec::new();
    for seed in 0..SEEDS {
        let index = cast::to_usize(seed);
        let mut sides: Vec<&str> = match variant {
            Variant::Plain => vec!["low", "high"],
            Variant::Learn | Variant::Online { .. } => vec!["low", "high", "low-high", "high-low"],
            Variant::Reserve { .. } => vec!["high-low"],
        };
        if seed % 2 == 0 {
            sides.reverse();
        }
        let modes: Vec<&str> = match variant {
            Variant::Plain => {
                let mut pair = vec!["forward", "rotate"];
                if (seed / 2) % 2 == 0 {
                    pair.reverse();
                }
                pair
            }
            Variant::Learn => cycled(&permutations(&["forward", "rotate", "auto"]), index),
            Variant::Online { .. } => cycled(&permutations(&["auto", "rotate", "online"]), index),
            Variant::Reserve { .. } => {
                let mut arms = rotated(&["auto", "rotate", "online", "reclaim"], index);
                if (index / arms.len()) % 2 == 1 {
                    arms.reverse();
                }
                arms
            }
        };
        for side in sides {
            jobs.extend(modes.iter().map(|&mode| Job { seed, side, mode }));
        }
    }
    jobs
}

/// The order for `index` when the orders are used in turn.
fn cycled(orders: &[Vec<&'static str>], index: usize) -> Vec<&'static str> {
    orders[index % orders.len()].clone()
}

/// The probe trace of a seed and the history shown to learning arms, as
/// ranks before a side is applied.
pub fn traces(variant: &Variant, seed: u64) -> (Vec<u64>, Vec<u64>) {
    let online = variant.correction().is_some();
    let (trace, history) = if online {
        (ONLINE_TRACE_SEED, ONLINE_HISTORY_SEED)
    } else {
        (TRACE_SEED, HISTORY_SEED)
    };
    (
        ranks(&mut PyRandom::new(trace + seed), 2 * PROBES),
        ranks(&mut PyRandom::new(history + seed), HISTORY),
    )
}

/// Keys for a side: ranks as they are when the side is low, mirrored when
/// it is high. The history follows the first word of the side, the probe
/// trace the last.
pub fn keyed(ranks: &[u64], low: bool) -> String {
    if low {
        payload(ranks)
    } else {
        payload(&mirrored(ranks))
    }
}

/// Switches of the load and of every probe.
fn base_settings(page: u64) -> Assignments {
    let mut settings = Assignments::new();
    settings
        .set("PC_PROBES", PROBES)
        .set("PC_LEAF_BYTES", page)
        .set("PC_PREDICT", 1)
        .set("PC_PAGE_PREFIX", page)
        .set("PC_BINARY", 1)
        .set("PC_BORROW", 1)
        .set("PC_MAPPING", "random");
    settings
}

/// Change the switches from the previous probe's to those of `mode`.
pub fn select(settings: &mut Assignments, variant: &Variant, mode: &str, band: u64) {
    let corrects = ["online", "reclaim"].contains(&mode);
    if let Some(correction) = variant.correction() {
        settings.set("PC_CORRECTION", if corrects { correction } else { "0" });
    }
    if variant.reserves() {
        settings.set("PC_FAULT_PROBE", 1).remove("PC_RECLAIM_PROBE");
        if mode == "reclaim" {
            settings.set("PC_RECLAIM_PROBE", 1);
        }
    }
    let rotate = match mode {
        "online" | "auto" | "reclaim" => "auto".to_owned(),
        "rotate" => band.to_string(),
        _ => "0".to_owned(),
    };
    settings.set("PC_ROTATE", rotate);
}

/// The command of one probe: cap, pin, the timing shell, then the engine
/// with its switches.
pub fn command(
    site: &Site,
    limit: u64,
    settings: &Assignments,
    exe: &str,
    db: &Path,
) -> Vec<String> {
    let mut words = site.cap.prefix(limit);
    words.extend(site.pin.prefix());
    words.extend(site.cap.shell(Report::Elapsed, limit));
    words.push(ENV.to_owned());
    words.extend(settings.words());
    words.extend([exe, "pc", &db.to_string_lossy(), "profile"].map(str::to_owned));
    words
}

/// The values of one probe that are the same in both of its rows.
pub struct Probe<'a> {
    pub variant: &'a Variant,
    /// Bytes of the page file, which the warming scan must touch in full.
    pub length: u64,
    /// Digest of the history file, recorded by learning comparisons.
    pub prior: Option<&'a str>,
}

/// The two rows of one probe after the round, hot, plan, cap and band
/// columns. The report holds optional lines in a fixed order around seven
/// fixed ones: warm-up, residency, open, two passes, wall time, kills.
///
/// # Errors
///
/// When a line is missing, is not the numbers expected, or disagrees with the probe or with
/// `digest`.
pub fn rows(probe: &Probe, mut lines: Vec<String>, digest: &str) -> io::Result<Vec<Vec<String>>> {
    let mut extra = Vec::new();
    if probe.variant.learns() {
        extra = split(&take(&mut lines, 0)?);
        require(int(&extra[0])? == HISTORY as i128, || {
            format!("the arm trained on {} keys, expected {HISTORY}", extra[0])
        })?;
        extra.extend(probe.prior.map(str::to_owned));
    }
    // After the two passes: page faults, then the correction's cost.
    let faults = if probe.variant.reserves() {
        split(&take(&mut lines, 5)?)
    } else {
        Vec::new()
    };
    if probe.variant.correction().is_some() {
        extra.extend(split(&take(&mut lines, 5)?));
    }
    extra.extend(faults);
    let [warm, resident, opened, first, second, total, kills] = lines
        .try_into()
        .map_err(|lines: Vec<String>| io::Error::other(format!("unexpected report {lines:?}")))?;
    let &[touched, warm_ns] = ints(&warm)?.as_slice() else {
        return Err(io::Error::other(format!("malformed warm-up line {warm:?}")));
    };
    require(
        touched == i128::from(probe.length) && int(&total)? > warm_ns && kills == "0",
        || {
            format!(
                "warm-up {warm:?} of {} bytes, wall {total} ns, {kills} kills",
                probe.length
            )
        },
    )?;
    [first, second]
        .iter()
        .map(|pass| {
            let &[read, _, p99, _, io] = ints(pass)?.as_slice() else {
                return Err(io::Error::other(format!("malformed pass line {pass:?}")));
            };
            let mut row = vec![touched.to_string(), digest.to_owned(), warm_ns.to_string()];
            row.extend(split(&resident));
            row.extend(split(&opened));
            row.extend([PROBES as i128, read, p99, io].map(|n| n.to_string()));
            row.push(total.clone());
            row.extend(extra.iter().cloned());
            Ok(row)
        })
        .collect()
}

/// The single page file of a freshly loaded store.
fn page_file(db: &Path) -> io::Result<std::path::PathBuf> {
    let mut found = fs::read_dir(db)?
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| {
            path.file_name()
                .is_some_and(|name| name.to_string_lossy().starts_with("pages."))
        });
    match (found.next(), found.next()) {
        (Some(path), None) => Ok(path),
        _ => Err(io::Error::other(
            "expected exactly one page file after the load",
        )),
    }
}

/// The driver with its confinement given, so it can run without a cap.
///
/// # Errors
///
/// With the usage text when `cap_mib` is not a number; when a file or directory cannot be read or
/// written; when a child fails or its report is malformed.
pub fn run_at(
    site: &Site,
    root: &Path,
    exe: &str,
    output: &str,
    cap_mib: &str,
    variant: &Variant,
) -> io::Result<()> {
    let limit = cap_mib.parse::<u64>().map_err(|_| usage(&ENTRY))? << 20;
    let page = page_bytes();
    let tmp = scratch(root)?;
    let mut out = csv(Path::new(output), &variant.header())?;
    let db = tmp.path().join("db");
    fs::create_dir(&db)?;
    let mut settings = base_settings(page);
    let load_env = settings
        .pairs()
        .fold(Environment::without_switches(), |env, (name, value)| {
            env.with(name, value)
        });
    let status = Trial::new(exe)
        .arg("pc")
        .arg(&db)
        .arg("load")
        .env(&load_env)
        .command()
        .status()?;
    require(status.success(), || {
        format!("the load failed with {status}")
    })?;
    let length = fs::metadata(page_file(&db)?)?.len();
    let width = block_bytes(&db)? * SCRATCH_BLOCKS;
    let band = length / BAND_SHARE / width * width;
    let trace = tmp.path().join("keys");
    let prior = tmp.path().join("prior");
    settings
        .set("PC_WARM_SCRATCH", width)
        .set("PC_BAND", band)
        .set("PC_POINT_TRACE", trace.display());
    let mut written: Option<(u64, &str)> = None;
    let mut digests = (String::new(), None);
    for job in schedule(variant) {
        if written != Some((job.seed, job.side)) {
            let (probe, history) = traces(variant, job.seed);
            if variant.learns() {
                let text = keyed(&history, job.side.starts_with("low"));
                fs::write(&prior, &text)?;
                settings.set("PC_HISTORY", prior.display());
                digests.1 = Some(sha256(text.as_bytes()));
            }
            let text = keyed(&probe, job.side.ends_with("low"));
            fs::write(&trace, &text)?;
            digests.0 = sha256(text.as_bytes());
            written = Some((job.seed, job.side));
        }
        require(evict(&db)?.after == 0, || "eviction failed".to_owned())?;
        select(&mut settings, variant, job.mode, band);
        let words = command(site, limit, &settings, exe, &db);
        let report = Trial::new(&words[0])
            .args(&words[1..])
            .limit(PROBE_LIMIT)
            .check()?;
        let probe = Probe {
            variant,
            length,
            prior: digests.1.as_deref(),
        };
        let lines = report.stdout.lines().map(str::to_owned).collect();
        for row in rows(&probe, lines, &digests.0)? {
            let mut fields = vec![
                job.seed.to_string(),
                job.side.to_owned(),
                job.mode.to_owned(),
                limit.to_string(),
                band.to_string(),
            ];
            fields.extend(row);
            out.row(&fields)?;
        }
        out.flush()?;
    }
    Ok(())
}

fn run(args: &[String]) -> io::Result<()> {
    let [exe, output, cpu, cap, tail @ ..] = args else {
        return Err(usage(&ENTRY));
    };
    let variant = Variant::parse(tail).ok_or_else(|| usage(&ENTRY))?;
    run_at(
        &Site::capped(cpu)?,
        &scratch_root()?,
        exe,
        output,
        cap,
        &variant,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        experiments::confined::{HOT, ROWS},
        platform::{MemoryCap, Pin},
    };

    fn reserve() -> Variant {
        Variant::Reserve {
            correction: "8388608".into(),
        }
    }

    #[test]
    fn schedules_balance_sides_and_arms() {
        let plain = schedule(&Variant::Plain);
        assert_eq!(plain.len(), 48);
        let first: Vec<_> = plain[..4].iter().map(|j| (j.side, j.mode)).collect();
        assert_eq!(
            first,
            [
                ("high", "rotate"),
                ("high", "forward"),
                ("low", "rotate"),
                ("low", "forward")
            ]
        );
        assert_eq!((plain[4].side, plain[8].mode), ("low", "forward"));
        let learn = schedule(&Variant::Learn);
        assert_eq!(learn.len(), 12 * 4 * 3);
        assert_eq!(learn[12].mode, "forward");
        assert_eq!(learn[13].mode, "auto");
        let reserve = schedule(&reserve());
        assert_eq!(reserve.len(), 48);
        let modes = |seed: usize| {
            reserve[seed * 4..][..4]
                .iter()
                .map(|j| j.mode)
                .collect::<Vec<_>>()
        };
        assert_eq!(modes(1), ["rotate", "online", "reclaim", "auto"]);
        assert_eq!(modes(5), ["auto", "reclaim", "online", "rotate"]);
        assert!(reserve.iter().all(|j| j.side == "high-low"));
    }

    #[test]
    fn switches_follow_the_arm() {
        let mut settings = base_settings(4096);
        select(&mut settings, &reserve(), "reclaim", 77);
        assert_eq!(
            settings.words()[7..],
            [
                "PC_CORRECTION=8388608",
                "PC_FAULT_PROBE=1",
                "PC_RECLAIM_PROBE=1",
                "PC_ROTATE=auto"
            ]
        );
        select(&mut settings, &reserve(), "rotate", 77);
        assert_eq!(
            settings.words()[7..],
            ["PC_CORRECTION=0", "PC_FAULT_PROBE=1", "PC_ROTATE=77"]
        );
        let site = Site {
            cap: MemoryCap::UserService,
            pin: Pin::Cpus("3".into()),
            timer: "timer".into(),
        };
        let words = command(&site, 1 << 20, &settings, "cold", Path::new("/t/db"));
        assert_eq!(
            words[5..12],
            [
                "-p",
                "MemoryMax=1048576",
                "-p",
                "MemorySwapMax=0",
                "taskset",
                "-c",
                "3"
            ]
        );
        assert_eq!(words[12..14], ["bash", "-c"]);
        assert_eq!(words[15..18], ["probe", "1048576", "/usr/bin/env"]);
        assert_eq!(words[words.len() - 4..], ["cold", "pc", "/t/db", "profile"]);
    }

    #[test]
    fn reads_reports_of_every_variant() {
        let fixed = [
            "100,50",
            "25,1,1,0",
            "7,8",
            "10,0,12,0,14",
            "20,0,22,0,24",
            "999",
            "0",
        ];
        let report = |extra: &[(usize, &str)]| {
            let mut lines: Vec<String> = fixed.iter().map(|l| (*l).to_owned()).collect();
            for (at, line) in extra {
                lines.insert(*at, (*line).to_owned());
            }
            lines
        };
        let plain = Probe {
            variant: &Variant::Plain,
            length: 100,
            prior: None,
        };
        let rows_plain = rows(&plain, report(&[]), "d").unwrap();
        assert_eq!(
            rows_plain[0].join(","),
            "100,d,50,25,1,1,0,7,8,4096,10,12,14,999"
        );
        assert_eq!(rows_plain[1][10..13], ["20", "22", "24"]);
        let variant = reserve();
        let full = Probe {
            variant: &variant,
            length: 100,
            prior: Some("p"),
        };
        // Training line first; after the passes the faults, then the correction.
        let lines = report(&[(0, "128,1,33"), (6, "5,6"), (7, "70,80,90")]);
        let rows_full = rows(&full, lines, "d").unwrap();
        assert_eq!(rows_full[0][14..].join(","), "128,1,33,p,70,80,90,5,6");
        assert!(rows(&plain, report(&[(0, "extra")]), "d").is_err());
        let short = Probe {
            variant: &Variant::Plain,
            length: 101,
            prior: None,
        };
        assert!(rows(&short, report(&[]), "d").is_err());
    }

    #[test]
    fn sides_mirror_the_trace() {
        let (probe, history) = traces(&Variant::Learn, 0);
        assert_eq!((probe.len(), history.len()), (2 * PROBES, HISTORY));
        // random.Random(399) under CPython 3.14.
        assert!(keyed(&probe, true).starts_with("67224 527 7629 "));
        assert!(keyed(&probe, false).starts_with(&format!("{} ", ROWS - 1 - 67224)));
        assert!(probe.iter().filter(|&&rank| rank < HOT).count() > PROBES);
    }
}
