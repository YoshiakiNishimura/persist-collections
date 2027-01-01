//! Point reads under a memory cap: every probe runs in its own transient
//! control group on a pinned CPU and makes two checked passes in one
//! process. Uses the `cold` example and its RocksDB and LMDB companion on Linux with a
//! systemd user manager; `TMPDIR` must be a native filesystem.
//!
//! One trailing option selects one comparison. The comparisons grew out of
//! each other, so most options imply earlier ones: [`Flags`] records which
//! properties a comparison has, and each later stage asks only for the
//! properties it depends on.
use super::{
    Entry,
    checked::{int, ints, require, split, take},
    confined::{HOT, ROWS, Site, ranks, sha256},
    csv, usage,
};
use crate::cast;
use crate::{
    host::{block_bytes, cache::evict, page_bytes},
    platform::{Assignments, ENV, Report},
    process::{Trial, scratch, scratch_root},
    pyrandom::PyRandom,
    schedule::{alternated, permutations, rotated},
    stats::{median, median_int},
    table::Table,
    workload::payload,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs, io,
    path::{Path, PathBuf},
    time::Duration,
};

pub const ENTRY: Entry = Entry {
    name: "pressure",
    usage: "<rust-cold> <native-cold> <output.csv> <cap-mib[,cap-mib...]> <probes> <cpu> [comparison option and its arguments]",
    run,
};

const HEADER: &str = "plan,round,pass,count,cap_bytes,db_bytes,resident_before,open_ns,open_io,read_ns,p50_ns,p99_ns,p999_ns,io_bytes,peak_bytes,max_events,oom_kill,file_after,second_seed,unique_first,unique_second,shared_keys,batch_size,window,period";
/// Seed of the first pass, the same in every probe of every comparison.
const FIRST_SEED: u64 = 17;
/// The 64-bit golden-ratio increment that spreads the second-pass seeds of
/// successive rounds.
const SEED_STEP: u64 = 0x9E37_79B9_7F4A_7C15;
/// Multiplier of the key generator in the `cold` example (Knuth's MMIX
/// linear congruential generator); the driver replays it to count keys.
const KEY_MULTIPLIER: u64 = 6_364_136_223_846_793_005;
/// The generator's top bits select one of 2^18 rows.
const KEY_SHIFT: u32 = 46;
/// A load or a probe of the slowest archived engine takes under a minute.
const CHILD_LIMIT: Duration = Duration::from_secs(600);
/// The scan buffer of a warming probe, in filesystem blocks.
const SCRATCH_BLOCKS: u64 = 32;
/// Lines of every report after the optional ones are removed: open, two
/// passes, and the four counters of the control group.
const REPORT_LINES: usize = 7;
/// Position of the group's `oom_kill` count among those lines.
const KILLS: usize = 5;
/// Pilot measurements for the calibrated warm-up and store sizes for the
/// placement choice, relative to `tools/bench`.
const PILOT: &str = "measurements/ram376-128.csv";
const SIZES: &str = "measurements/ram392.csv";
/// Batch shape of the scheduled-hint comparisons.
const TRACE_BATCH: [u64; 3] = [32, 8, 16];
/// Engines of the RocksDB and LMDB companion.
const NATIVE: [&str; 2] = ["lmdb-random", "rocksdb"];
/// Plans that are the `pc` engine under switches without being a value
/// cache budget.
const PC_PLANS: [&str; 13] = [
    "budgeted",
    "direct",
    "ahead",
    "adaptive",
    "pread",
    "mapped",
    "dense",
    "auto-placement",
    "normal",
    "positioned",
    "no-branch",
    "file-normal",
    "map-normal",
];
/// A changing trace leaves its layout after seven eighths of the first
/// pass.
const PHASE_SPLIT: (usize, usize) = (7, 8);
const LAYOUTS: [&str; 2] = ["clustered", "scattered"];
/// Rounds of the comparisons whose step variants need all six orders of
/// three, and of the four-plan advice cross, which repeats them.
const VARIANT_ROUNDS: usize = 6;
const CROSSED_ROUNDS: usize = 12;
/// The value-cache budgets are named in units of this many entries.
const BUDGET_UNIT: u64 = 1024;
/// The words of a batch option: its name, width, window and period.
const BATCH_WORDS: usize = 4;
/// A load with gaps may spend one eighth of the encoded leaf bytes on
/// them, and at most one eighth of the cap.
const GAP_DIVISOR: u64 = 8;
/// A bounded warm-up may fill one quarter of the cap; a handoff reserve
/// holds back three quarters of it.
const WARM_SHARE: u64 = 4;
const RESERVE_QUARTERS: u64 = 3;
/// Numbers a preload program reports after the bytes it touched, the
/// counters of a scheduled-hint probe, and those of a value cache.
const PRELOAD_METRICS: usize = 7;
const HINT_COUNTERS: usize = 4;
const CACHE_COUNTERS: usize = 4;
/// The columns of a batch shape, and where they start among the trace
/// columns (after the seed and three key counts).
const BATCH_COLUMNS: usize = 3;
const BATCH_COLUMN: usize = 4;

/// Properties of the selected comparison. A field is true when the option
/// that introduced the property, or any option built on it, was given.
#[expect(
    clippy::struct_excessive_bools,
    reason = "each field is an independent command-line option, not a state"
)]
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Flags {
    /// Batched reads: three `pc` plans, or seven arms with `five`.
    pub batch: bool,
    pub five: bool,
    /// Each arm also runs with sorted batches.
    pub sort_batch: bool,
    /// Two caps for every plan.
    pub capacity: bool,
    /// A new second-pass seed per round.
    pub fresh: bool,
    /// Hot-key traces from files, clustered and scattered.
    pub locality: bool,
    /// Value-cache counters are reported.
    pub values: bool,
    pub auto: bool,
    /// The second pass changes its key layout part-way.
    pub phase_change: bool,
    pub handoff: bool,
    pub five_phase: bool,
    pub mapped_phase: bool,
    /// The shell reads the store's files before the probe.
    pub warm: bool,
    /// The probe is run through the timer, with and without a preload.
    pub startup: bool,
    /// The engine warms a prefix itself.
    pub prefix: bool,
    pub bounded: bool,
    pub ranges: bool,
    pub calibrated: bool,
    /// Every cap in every round.
    pub sweep: bool,
    pub advice: bool,
    pub crossed: bool,
    /// A preload program runs in front of the probe.
    pub orders: bool,
    pub coverage: bool,
    pub batch_trace: bool,
    pub pipeline: bool,
    pub packing: bool,
    pub spans: bool,
    pub gaps: bool,
    pub span_hints: bool,
    pub merged: bool,
    pub placement: bool,
    pub sampled: bool,
}

impl Flags {
    /// Derive the properties from the words after the six fixed arguments.
    /// An option with the wrong number of arguments derives nothing and is
    /// rejected by [`Request::parse`].
    pub fn of(tail: &[String]) -> Self {
        let first = |name: &str| tail.first().is_some_and(|word| word == name);
        let alone = |name: &str| tail.len() == 1 && first(name);
        let with = |name: &str, arguments: usize| first(name) && tail.len() == 1 + arguments;
        let mut f = Self::default();
        f.sort_batch = first("--five-sort");
        f.five = f.sort_batch || first("--five-batch");
        f.batch = (f.five || first("--batch")) && tail.len() == BATCH_WORDS;
        f.capacity = alone("--five-capacity");
        f.calibrated = alone("--calibrated");
        f.ranges = alone("--reverse-range");
        f.bounded = f.ranges || alone("--bounded-prefix");
        f.prefix = f.bounded || f.calibrated || alone("--prefix");
        f.startup = f.prefix || alone("--startup");
        f.sampled = with("--sampled", 2);
        f.placement = f.sampled || alone("--placement");
        f.gaps = with("--gap-budget", 1);
        f.merged = with("--merged", 1);
        f.span_hints = f.merged || with("--span-hints", 1);
        f.spans = f.span_hints || f.gaps || with("--spans", 1);
        f.packing = f.spans || f.placement || alone("--packing");
        f.crossed = alone("--crossed");
        f.coverage = with("--coverage", 1);
        f.pipeline = first("--pipeline-trace");
        f.batch_trace = (f.pipeline || first("--batch-trace")) && tail.len() == 2;
        f.orders = f.batch_trace || f.spans || f.coverage || with("--orders", 1);
        f.advice = f.orders || f.crossed || alone("--advice");
        f.sweep = f.advice || f.packing || alone("--preload-sweep");
        f.mapped_phase = f.sweep || f.startup || alone("--warm-map") || alone("--cold-map");
        f.warm = f.sweep || alone("--warm-phase") || alone("--warm-map");
        f.five_phase = f.mapped_phase || f.warm || alone("--five-phase");
        f.handoff = alone("--handoff");
        f.phase_change = f.handoff || f.five_phase || alone("--phase-cache");
        f.auto = f.phase_change || alone("--auto-cache");
        f.values = f.auto || alone("--value-cache");
        f.locality = f.values || alone("--locality");
        f.fresh = f.locality || f.capacity || f.batch || alone("--fresh");
        f
    }

    /// The constant mixed into the second-pass seed, so that comparisons
    /// that would otherwise share traces draw different ones. The values
    /// are the numbers of the notebook entries that introduced them.
    fn seed_marks(&self) -> Vec<u64> {
        let orders = if self.pipeline {
            0x455
        } else if self.batch_trace {
            0x454
        } else if self.merged {
            0x453
        } else if self.span_hints {
            0x452
        } else if self.gaps {
            0x451
        } else if self.spans {
            0x450
        } else if self.coverage {
            0x449
        } else {
            0x400
        };
        [
            (self.phase_change, 0x368),
            (self.orders, orders),
            (self.crossed, 0x398),
            (self.placement, if self.sampled { 0x394 } else { 0x393 }),
            (self.calibrated, 0x377),
        ]
        .into_iter()
        .filter_map(|(on, mark)| on.then_some(mark))
        .collect()
    }

    /// The second-pass seed of 0-based round `round`.
    pub fn second_seed(&self, round: usize) -> u64 {
        let base = if self.fresh {
            FIRST_SEED.wrapping_add((round as u64 + 1).wrapping_mul(SEED_STEP))
        } else {
            FIRST_SEED
        };
        self.seed_marks()
            .into_iter()
            .fold(base, |seed, mark| seed ^ mark)
    }

    pub fn header(&self) -> String {
        let groups = [
            (self.locality, "layout,trace_sha256,first_hot,second_hot"),
            (
                self.values,
                "hits_both,misses_both,bypasses_both,evictions_both",
            ),
            (self.phase_change, "decisions"),
            (self.handoff || self.advice, "anon_kib"),
            (self.warm, "preloaded_bytes"),
            (self.startup, "warmed,warmup_ns,process_ns,total_ns"),
            (self.prefix, "prefix_bytes,prefix_ns"),
            (self.calibrated, "calibration"),
            (
                self.sampled,
                "sample_rows,reserve_bytes,dense_estimate,boundary_estimate,estimate_ns",
            ),
            (
                self.orders,
                "order,pivot,pages,missing,low_missing,prepare_ns,residency_ns,wall_ns",
            ),
            (self.spans, "observed,crossings,minor_faults,major_faults"),
            (self.span_hints, "accepted"),
            (
                self.batch_trace,
                "advised_batches,planned_pages,issued,accepted",
            ),
        ];
        groups
            .into_iter()
            .filter(|(on, _)| *on)
            .fold(HEADER.to_owned(), |header, (_, columns)| {
                header + "," + columns
            })
    }
}

/// The whole command line.
#[derive(Clone, Debug, PartialEq)]
pub struct Request {
    pub rust: String,
    pub native: String,
    pub output: String,
    /// Caps in bytes, in the order given.
    pub caps: Vec<u64>,
    /// Point reads per pass, as text for the CSV and as a number.
    pub probes: String,
    pub count: usize,
    pub cpu: String,
    pub flags: Flags,
    /// Arguments of the option: batch width, window and period; or sample
    /// rows and reserve bytes; or the preload program.
    pub extra: Vec<String>,
}

impl Request {
    /// The request of a command line: six positional arguments, then options.
    ///
    /// # Errors
    ///
    /// With the usage text when an argument is missing, and on an unknown option or a combination
    /// of options that cannot run together.
    pub fn parse(args: &[String]) -> io::Result<Self> {
        let [rust, native, output, mib, probes, cpu, tail @ ..] = args else {
            return Err(usage(&ENTRY));
        };
        let invalid =
            |message: &str| io::Error::new(io::ErrorKind::InvalidInput, message.to_owned());
        let flags = Flags::of(tail);
        let listed = mib.contains(',');
        if flags.batch && listed {
            return Err(invalid("batch comparison requires one cap"));
        }
        if !tail.is_empty() && !flags.fresh {
            return Err(invalid("unknown argument"));
        }
        if flags.fresh && !flags.batch && !flags.locality && !listed {
            return Err(invalid("fresh seeds supported only for capacity sweeps"));
        }
        let caps = mib
            .split(',')
            .map(|text| {
                text.trim()
                    .parse::<u64>()
                    .ok()
                    .filter(|&cap| cap > 0)
                    .map(|cap| cap << 20)
            })
            .collect::<Option<Vec<u64>>>()
            .filter(|caps| caps.iter().collect::<BTreeSet<_>>().len() == caps.len())
            .ok_or_else(|| invalid("expected distinct positive MiB caps"))?;
        let count = probes
            .parse()
            .map_err(|_| invalid("expected a probe count"))?;
        Ok(Self {
            rust: rust.clone(),
            native: native.clone(),
            output: output.clone(),
            caps,
            probes: probes.clone(),
            count,
            cpu: cpu.clone(),
            flags,
            extra: tail.iter().skip(1).cloned().collect(),
        })
    }
}

/// The plans of a comparison and the per-plan parameters of the value cache.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Catalog {
    pub plans: Vec<&'static str>,
    /// Value-cache policy and budget in units of 1024 entries, by plan.
    pub budgets: BTreeMap<&'static str, (&'static str, u64)>,
    /// Locality window in reads, by plan.
    pub windows: BTreeMap<&'static str, u64>,
    /// Reads after which the trace repeats, by plan.
    pub periods: BTreeMap<&'static str, u64>,
}

impl Catalog {
    pub fn of(f: &Flags) -> Self {
        let mut c = Self {
            plans: vec![
                "pread",
                "lmdb-random",
                "redb",
                "mapped",
                "sqlite",
                "rocksdb",
            ],
            budgets: [
                ("bypass", ("bypass", 0)),
                ("lru8", ("lru", 8)),
                ("lru16", ("lru", 16)),
                ("lru32", ("lru", 32)),
                ("fifo32", ("fifo", 32)),
            ]
            .into(),
            ..Self::default()
        };
        // An adaptive plan starts as a bypass with the largest budget.
        let adaptive = |c: &mut Self, names: &[&'static str]| {
            c.budgets
                .extend(names.iter().map(|&name| (name, ("bypass", 32))));
        };
        if f.values {
            c.plans = vec!["pread", "lru16", "fifo32", "bypass", "lru8", "lru32"];
        }
        if f.auto {
            c.windows = [("short", 512), ("medium", 2048), ("long", 8192)].into();
            adaptive(&mut c, &["short", "medium", "long"]);
            c.plans = vec!["pread", "short", "fifo32", "medium", "bypass", "long"];
        }
        if f.phase_change {
            c.periods = [("repeat16", 16384), ("repeat32", 32768)].into();
            c.windows = ["medium", "repeat16", "repeat32"]
                .map(|name| (name, 2048))
                .into();
            adaptive(&mut c, &["medium", "repeat16", "repeat32"]);
            c.plans = vec![
                "pread", "repeat16", "fifo32", "medium", "bypass", "repeat32",
            ];
        }
        if f.five_phase {
            let third = if f.mapped_phase { "mapped" } else { "repeat32" };
            c.plans = vec!["pread", "lmdb-random", third, "redb", "sqlite", "rocksdb"];
        }
        if f.advice {
            c.plans = vec![
                "dense",
                "lmdb-random",
                "normal",
                "redb",
                "positioned",
                "sqlite",
                "no-branch",
                "rocksdb",
            ];
        }
        if f.orders {
            c.plans = vec!["dense", "lmdb-random", "redb", "sqlite", "rocksdb"];
        }
        if f.crossed {
            c.plans = vec!["dense", "file-normal", "normal", "map-normal"];
        }
        if f.packing {
            c.plans = if f.gaps {
                vec!["mapped", "dense", "budgeted"]
            } else {
                vec!["mapped", "dense"]
            };
        }
        if f.span_hints {
            c.plans = if f.merged {
                vec!["span", "merged", "capped"]
            } else {
                vec!["dense", "first", "span"]
            };
        }
        if f.batch_trace {
            c.plans = if f.pipeline {
                vec!["merged", "planned", "pipeline"]
            } else {
                vec!["direct", "ahead", "merged", "adaptive", "planned"]
            };
        }
        if f.placement {
            c.plans.push("auto-placement");
        }
        if f.prefix {
            c.plans = vec!["pread", "mapped"];
        }
        if f.handoff {
            c.plans = vec![
                "repeat32",
                "trim",
                "reserve",
                "normal",
                "both",
                "reserveTrim",
            ];
            c.periods = c.plans.iter().map(|&name| (name, 32768)).collect();
            c.windows = c.plans.iter().map(|&name| (name, 2048)).collect();
            let plans = c.plans.clone();
            adaptive(&mut c, &plans);
        }
        c
    }

    /// True when the plan is the `pc` engine under switches.
    pub fn uses_pc(&self, f: &Flags, plan: &str) -> bool {
        f.batch_trace || f.span_hints || self.budgets.contains_key(plan) || PC_PLANS.contains(&plan)
    }

    /// The directory name of the store a plan reads. Plans that differ only
    /// in how they read share one store.
    pub fn store(&self, f: &Flags, plan: &str, cap: u64) -> String {
        let name = if f.span_hints {
            "dense"
        } else if self.uses_pc(f, plan) && !f.packing {
            "pread"
        } else {
            plan
        };
        if plan == "auto-placement" {
            // The chosen layout depends on the cap, so each cap has a store.
            format!("{name}{cap}")
        } else {
            name.to_owned()
        }
    }
}

/// What precedes the probe inside the cap, besides the shell's own preload.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Step {
    Plain,
    /// A preload program reads the store in this order first.
    Preload(&'static str),
    /// The timed comparison: 0 is cold; 1 and 2 are warmed, by the timer's
    /// preload or by the engine's own prefix scan in its first or second
    /// variant.
    Warmed(u8),
}

impl Step {
    fn label(self) -> Option<String> {
        match self {
            Self::Plain => None,
            Self::Preload(order) => Some(order.to_owned()),
            Self::Warmed(level) => Some(level.to_string()),
        }
    }

    fn level(self) -> u8 {
        match self {
            Self::Warmed(level) => level,
            _ => 0,
        }
    }
}

/// One probe of a round.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Arm {
    pub plan: &'static str,
    pub cap: u64,
    pub layout: Option<&'static str>,
    pub step: Step,
    pub sorted: bool,
}

fn arm(plan: &'static str, cap: u64) -> Arm {
    Arm {
        plan,
        cap,
        layout: None,
        step: Step::Plain,
        sorted: false,
    }
}

/// Rounds of arms. Within a comparison every plan, cap, layout and step
/// variant takes every position equally often.
///
/// # Errors
///
/// When the flags need a different number of caps than `caps` holds.
pub fn schedule(f: &Flags, plans: &[&'static str], caps: &[u64]) -> io::Result<Vec<Vec<Arm>>> {
    let invalid = |message: &str| io::Error::new(io::ErrorKind::InvalidInput, message.to_owned());
    let flip = |round: usize| round % 2 == 1;
    let base: Vec<Vec<Arm>> = if f.locality {
        if !f.sweep && caps.len() != 1 {
            return Err(invalid("locality requires one cap"));
        }
        let rounds = if f.crossed {
            CROSSED_ROUNDS
        } else if f.orders || f.prefix || f.packing {
            VARIANT_ROUNDS
        } else {
            plans.len()
        };
        (0..rounds)
            .map(|round| {
                let mut arms = Vec::new();
                for plan in rotated(plans, round % plans.len()) {
                    for layout in alternated(LAYOUTS, flip(round)) {
                        // A sweep cycles the first cap and reverses the cap
                        // order for the scattered layout.
                        let mut limits = if f.sweep {
                            rotated(caps, round % caps.len())
                        } else {
                            vec![caps[0]]
                        };
                        if layout == "scattered" {
                            limits.reverse();
                        }
                        arms.extend(limits.into_iter().map(|cap| Arm {
                            layout: Some(layout),
                            ..arm(plan, cap)
                        }));
                    }
                }
                arms
            })
            .collect()
    } else if f.capacity {
        let &[low, high] = caps else {
            return Err(invalid("paired capacity comparison requires two caps"));
        };
        (0..plans.len())
            .map(|round| {
                rotated(plans, round)
                    .into_iter()
                    .flat_map(|plan| alternated([low, high], flip(round)).map(|cap| arm(plan, cap)))
                    .collect()
            })
            .collect()
    } else if f.five {
        let arms = [
            "direct",
            "lmdb-random",
            "ahead",
            "sqlite",
            "adaptive",
            "redb",
            "rocksdb",
        ];
        (0..arms.len())
            .map(|round| {
                rotated(&arms, round)
                    .into_iter()
                    .map(|plan| arm(plan, caps[0]))
                    .collect()
            })
            .collect()
    } else if f.batch {
        permutations(&["direct", "ahead", "adaptive"])
            .into_iter()
            .map(|order| order.into_iter().map(|plan| arm(plan, caps[0])).collect())
            .collect()
    } else if caps.len() == 1 {
        (0..plans.len())
            .map(|round| {
                rotated(plans, round)
                    .into_iter()
                    .map(|plan| arm(plan, caps[0]))
                    .collect()
            })
            .collect()
    } else {
        // Several caps without an option: positioned against mapped reads.
        (0..caps.len())
            .map(|round| {
                rotated(caps, round)
                    .into_iter()
                    .flat_map(|cap| {
                        alternated(["pread", "mapped"], flip(round)).map(|plan| arm(plan, cap))
                    })
                    .collect()
            })
            .collect()
    };
    base.into_iter()
        .enumerate()
        .map(|(round, arms)| {
            let steps: Vec<Step> = if f.orders {
                if f.coverage {
                    nth_order(&["cold", "prefix", "forward"], round)?
                        .into_iter()
                        .map(Step::Preload)
                        .collect()
                } else if f.spans || f.batch_trace {
                    alternated(["cold", "forward"], flip(round))
                        .map(Step::Preload)
                        .to_vec()
                } else {
                    alternated(["forward", "rotate"], flip(round))
                        .map(Step::Preload)
                        .to_vec()
                }
            } else if f.bounded {
                nth_order(&[0, 1, 2], round)?
                    .into_iter()
                    .map(Step::Warmed)
                    .collect()
            } else if f.startup {
                alternated([0, 1], flip(round)).map(Step::Warmed).to_vec()
            } else {
                vec![Step::Plain]
            };
            let sorts = if f.sort_batch {
                alternated([false, true], flip(round)).to_vec()
            } else {
                vec![false]
            };
            Ok(arms
                .into_iter()
                .flat_map(|arm| steps.iter().map(move |&step| Arm { step, ..arm }))
                .flat_map(|arm| sorts.iter().map(move |&sorted| Arm { sorted, ..arm }))
                .collect())
        })
        .collect()
}

/// The order of three variants in round `round`: all six orders in turn.
fn nth_order<T: Clone>(items: &[T], round: usize) -> io::Result<Vec<T>> {
    permutations(items)
        .into_iter()
        .nth(round)
        .ok_or_else(|| io::Error::other(format!("no variant order for round {round}")))
}

/// The distinct rows a pass with `seed` reads, replaying the engine's
/// generator.
pub fn keys(seed: u64, count: usize) -> BTreeSet<u64> {
    let mut state = seed;
    (0..count)
        .map(|_| {
            state = state.wrapping_mul(KEY_MULTIPLIER).wrapping_add(1);
            state >> KEY_SHIFT
        })
        .collect()
}

/// The seed and key-overlap columns of generated passes.
pub fn overlap(second: u64, count: usize) -> Vec<String> {
    let (first, next) = (keys(FIRST_SEED, count), keys(second, count));
    vec![
        second.to_string(),
        first.len().to_string(),
        next.len().to_string(),
        first.intersection(&next).count().to_string(),
    ]
}

/// A hot-key trace for one layout: the text of the trace file and the
/// columns that describe it (seed, distinct keys per pass and shared, three
/// empty batch columns, layout, digest, hot reads per pass).
#[derive(Clone, Debug, PartialEq)]
pub struct HotTrace {
    pub layout: &'static str,
    pub text: String,
    pub details: Vec<String>,
}

/// Both layouts of one round's trace. The two passes have the same ranks
/// and reuse distances under both layouts; `clustered` uses a rank as the
/// key, `scattered` a fixed permutation of it. With `phase_change` a trace
/// starts in the named layout and continues in the other one, and with
/// `ranges` its keys are counted from the top.
///
/// # Errors
///
/// When `seed` does not fit the generator.
pub fn hot_traces(
    seed: u64,
    count: usize,
    phase_change: bool,
    ranges: bool,
) -> io::Result<Vec<HotTrace>> {
    let mut rng = PyRandom::new(seed);
    let (first, second) = (ranks(&mut rng, count), ranks(&mut rng, count));
    let both: Vec<u64> = first.iter().chain(&second).copied().collect();
    let shuffle_seed = seed
        .checked_add(1)
        .ok_or_else(|| io::Error::other("trace seed out of range"))?;
    let shuffled = || {
        let mut order: Vec<u64> = (0..ROWS).collect();
        PyRandom::new(shuffle_seed).shuffle(&mut order);
        order
    };
    let order = shuffled();
    let distinct = |keys: &[u64]| keys.iter().copied().collect::<BTreeSet<u64>>();
    let hot = |ranks: &[u64]| ranks.iter().filter(|&&rank| rank < HOT).count();
    let split = count * PHASE_SPLIT.0 / PHASE_SPLIT.1;
    Ok(LAYOUTS
        .iter()
        .map(|&layout| {
            let scattered = layout == "scattered";
            let actual: Vec<u64> = if phase_change {
                both.iter()
                    .enumerate()
                    .map(|(i, &rank)| {
                        if (i < split) == scattered {
                            order[cast::to_usize(rank)]
                        } else {
                            rank
                        }
                    })
                    .map(|key| if ranges { ROWS - 1 - key } else { key })
                    .collect()
            } else if scattered {
                both.iter()
                    .map(|&rank| order[cast::to_usize(rank)])
                    .collect()
            } else {
                both.clone()
            };
            // Without a phase change the distinct counts are those of the
            // ranks, which a permutation preserves.
            let counted = if phase_change { &actual } else { &both };
            let (a, b) = (distinct(&counted[..count]), distinct(&counted[count..]));
            let text = payload(&actual);
            let details = vec![
                seed.to_string(),
                a.len().to_string(),
                b.len().to_string(),
                a.intersection(&b).count().to_string(),
                String::new(),
                String::new(),
                String::new(),
                layout.to_owned(),
                sha256(text.as_bytes()),
                hot(&first).to_string(),
                hot(&second).to_string(),
            ];
            HotTrace {
                layout,
                text,
                details,
            }
        })
        .collect())
}

/// Everything fixed for the whole run that the stages need.
pub struct Context<'a> {
    pub request: &'a Request,
    pub catalog: Catalog,
    /// The host's page size.
    pub page: u64,
    /// Expected store bytes of the dense and the page-aligned layout, for
    /// the placement comparisons.
    pub estimates: BTreeMap<String, u64>,
}

/// The engine invocation of one plan: the switches, the program and the
/// engine name it is given.
#[derive(Clone, Debug, PartialEq)]
pub struct Launch {
    pub switches: Assignments,
    pub program: String,
    pub engine: String,
}

impl Launch {
    /// `/usr/bin/env NAME=value ... program engine directory mode`.
    pub fn words(&self, directory: &Path, mode: &str) -> Vec<String> {
        let mut words = vec![ENV.to_owned()];
        words.extend(self.switches.words());
        words.extend(
            [
                &self.program,
                &self.engine,
                &*directory.to_string_lossy(),
                mode,
            ]
            .map(str::to_owned),
        );
        words
    }
}

/// The switches of `plan` in `mode` (`load` or `profile`). `allowance` is
/// the cap a load may plan for.
///
/// # Errors
///
/// When the plan needs a size estimate the context lacks.
pub fn launch(
    cx: &Context,
    plan: &str,
    mode: &str,
    second: u64,
    trace: Option<&Path>,
    allowance: u64,
) -> io::Result<Launch> {
    let (f, request, catalog) = (&cx.request.flags, cx.request, &cx.catalog);
    let engine = if catalog.uses_pc(f, plan) { "pc" } else { plan };
    let program = if NATIVE.contains(&engine) {
        &request.native
    } else {
        &request.rust
    };
    let first_cap = request.caps[0];
    let mut env = Assignments::new();
    env.set("PC_PROBES", &request.probes)
        .set("PC_SECOND_SEED", second);
    if let Some(&(policy, budget)) = catalog.budgets.get(plan).filter(|_| f.values) {
        env.set("PC_VALUE_CACHE", policy)
            .set("PC_VALUE_ENTRIES", budget * BUDGET_UNIT);
    }
    if let Some(window) = catalog.windows.get(plan).filter(|_| f.auto) {
        env.set("PC_LOCALITY_WINDOW", window)
            .set("PC_PAGE_SLOTS", first_cap / cx.page);
    }
    if f.phase_change {
        env.set("PC_PHASE", 1);
        if let Some(period) = catalog.periods.get(plan) {
            env.set("PC_REPEAT", period);
        }
    }
    if f.handoff {
        env.set("PC_HANDOFF", 1).set("PC_LIMIT", first_cap);
        if ["reserve", "reserveTrim"].contains(&plan) {
            env.set("PC_RESERVE", RESERVE_QUARTERS * first_cap / WARM_SHARE);
        }
        if ["trim", "both", "reserveTrim"].contains(&plan) {
            env.set("PC_TRIM", 1);
        }
        if ["normal", "both"].contains(&plan) {
            env.set("PC_BYPASS_NORMAL", 1);
        }
    }
    if f.advice {
        env.set("PC_LIVE_ANON", 1);
    }
    if let Some(trace) = trace {
        env.set("PC_POINT_TRACE", trace.display());
    }
    let batch = f.batch.then(|| &request.extra[..BATCH_COLUMNS]);
    if let Some([width, ..]) = batch {
        env.set("PC_BATCH_SIZE", width);
    }
    if engine == "pc" {
        env.set("PC_LEAF_BYTES", cx.page)
            .set("PC_LEAF_BOUNDARY", cx.page)
            .set("PC_PREDICT", 1)
            .set("PC_RANDOM", 1)
            .set("PC_PAGE_PREFIX", cx.page)
            .set("PC_BINARY", 1)
            .set("PC_BORROW", 1);
        if let Some([width, window, period]) = batch {
            env.set("PC_BATCH_PLAN", plan)
                .set("PC_BATCH_SIZE", width)
                .set("PC_HINT_WINDOW", window)
                .set("PC_HINT_PERIOD", period);
        }
        if f.batch_trace {
            let [width, window, period] = TRACE_BATCH;
            env.set("PC_BATCH_TRACE", 1)
                .set("PC_BATCH_PLAN", plan)
                .set("PC_BATCH_SIZE", width)
                .set("PC_HINT_WINDOW", window)
                .set("PC_HINT_PERIOD", period);
        }
        if f.spans {
            env.set("PC_SPANS", 1);
        }
        if plan == "budgeted" && mode == "load" {
            env.set("PC_GAP_DIVISOR", GAP_DIVISOR)
                .set("PC_GAP_CAP", allowance / GAP_DIVISOR);
        }
        if f.span_hints {
            env.set("PC_SPAN_HINT", plan);
        }
        if f.span_hints || (f.advice && !f.spans) || plan == "dense" {
            env.remove("PC_LEAF_BOUNDARY");
        }
        if plan == "auto-placement" && mode == "load" {
            let estimate = |layout: &str| {
                cx.estimates
                    .get(layout)
                    .ok_or_else(|| io::Error::other(format!("no size estimate for {layout}")))
            };
            env.set("PC_LAYOUT_BUDGET", allowance)
                .set("PC_DENSE_ESTIMATE", estimate("dense")?)
                .set("PC_BOUNDARY_ESTIMATE", estimate("mapped")?);
        }
        if ["mapped", "dense", "auto-placement"].contains(&plan) {
            env.set("PC_MAPPING", "random");
        }
        if f.advice && plan != "positioned" {
            env.set(
                "PC_MAPPING",
                if plan == "normal" { "normal" } else { "random" },
            );
        }
        for (name, switch) in [
            ("map-normal", "PC_MAP_NORMAL"),
            ("file-normal", "PC_FILE_NORMAL"),
            ("no-branch", "PC_NO_BRANCH"),
        ] {
            if plan == name {
                env.set(switch, 1);
            }
        }
    }
    Ok(Launch {
        switches: env,
        program: program.clone(),
        engine: engine.to_owned(),
    })
}

/// The calibration handed to a cost-based warm-up: the cap, the reads of
/// both passes, the pilot's median per-read time cold and warmed, and its
/// median warm-up time, all rounded to whole nanoseconds.
#[expect(
    clippy::cast_precision_loss,
    reason = "a per-read time is a ratio of measured integers"
)]
pub fn costs(pilot: &Table, plan: &str, cap: u64, count: usize) -> String {
    let group: Vec<_> = pilot.rows().filter(|row| row.get("plan") == plan).collect();
    let per_read = |warmed: &str| {
        cast::whole_to_i64(
            median(
                group
                    .iter()
                    .filter(|row| row.get("warmed") == warmed)
                    .map(|row| row.int("read_ns") as f64 / row.int("count") as f64),
            )
            .round_ties_even(),
        )
    };
    let setup = cast::whole_to_i64(
        median_int(
            group
                .iter()
                .filter(|row| row.get("warmed") == "1")
                .map(|row| row.int("prefix_ns")),
        )
        .f64()
        .round_ties_even(),
    );
    format!(
        "{cap},{},{},{},{setup}",
        2 * count,
        per_read("0"),
        per_read("1")
    )
}

/// The switches a warmed, self-warming probe adds behind all others.
pub fn warm_switches(
    f: &Flags,
    arm: &Arm,
    calibration: Option<&str>,
    scratch_bytes: u64,
) -> Vec<(&'static str, String)> {
    let level = arm.step.level();
    let mut added = Vec::new();
    if !(f.prefix && level > 0) {
        return added;
    }
    if f.ranges && level == 1 {
        added.push(("PC_WARM_TAIL", "1".to_owned()));
    }
    if f.ranges || (f.bounded && level == 2) {
        added.push(("PC_WARM_LIMIT", (arm.cap / WARM_SHARE).to_string()));
    }
    if let Some(calibration) = calibration {
        added.push(("PC_WARM_COSTS", calibration.to_owned()));
    }
    added.push(("PC_WARM_SCRATCH", scratch_bytes.to_string()));
    added
}

/// The command of one probe: cap, the accounting shell with its optional
/// preload directory, pin, optional timer and preload program, engine.
pub fn command(
    site: &Site,
    cx: &Context,
    arm: &Arm,
    launch: &Launch,
    directory: &Path,
) -> Vec<String> {
    let f = &cx.request.flags;
    let place = directory.to_string_lossy().into_owned();
    let skip = || "-".to_owned();
    let mut words = site.cap.prefix(arm.cap);
    words.extend(site.cap.shell(Report::Charges, arm.cap));
    words.push(if f.warm && !f.orders {
        place.clone()
    } else {
        skip()
    });
    words.extend(site.pin.prefix());
    if f.startup {
        // The timer preloads the files itself, except when the engine warms.
        let preload = arm.step.level() > 0 && !f.prefix;
        words.push(site.timer.to_string_lossy().into_owned());
        words.push(if preload { place.clone() } else { skip() });
    }
    if let Step::Preload(order) = arm.step {
        words.extend([cx.request.extra[0].clone(), place.clone(), order.to_owned()]);
    }
    words.extend(launch.words(directory, "profile"));
    words
}

/// What the driver knows about a probe before it runs.
pub struct Expectation<'a> {
    pub arm: &'a Arm,
    /// Store bytes and pages found by the eviction.
    pub size: u64,
    pub pages: u64,
    /// Columns that describe the trace: seed, key overlap, batch shape, and
    /// for file traces layout, digest and hot reads.
    pub details: Vec<String>,
    pub calibration: Option<String>,
    /// Columns of the size estimate, for the sampled placement.
    pub sample: &'a [String],
}

/// Peel the optional lines off a report in the order the engine and the
/// wrappers print them, check each against what the driver knows, and
/// return the remaining seven lines and the trailing columns of both rows.
///
/// # Errors
///
/// When a line is missing, is not the numbers expected, or disagrees with what the driver knows.
/// The message names the first difference.
pub fn digest(
    cx: &Context,
    known: Expectation,
    mut lines: Vec<String>,
) -> io::Result<(Vec<String>, Vec<String>)> {
    let (f, arm) = (&cx.request.flags, known.arm);
    let reads = 2 * cx.request.count as i128;
    let budgeted = cx.catalog.budgets.contains_key(arm.plan);
    let level = arm.step.level();
    let mut details = known.details;
    let text = |numbers: &[i128]| numbers.iter().map(i128::to_string).collect::<Vec<_>>();
    let (mut scheduled, mut observed, mut preload) = (Vec::new(), Vec::new(), Vec::new());
    let mut touched = 0;
    if let Step::Preload(order) = arm.step {
        if f.batch_trace {
            scheduled = ints(&take(&mut lines, 4)?)?;
            require(
                scheduled.len() == HINT_COUNTERS && scheduled[3] <= scheduled[2],
                || format!("hint counters {scheduled:?}"),
            )?;
            for (column, value) in details.iter_mut().skip(BATCH_COLUMN).zip(TRACE_BATCH) {
                *column = value.to_string();
            }
        }
        if f.spans {
            observed = ints(&take(&mut lines, 4)?)?;
            if f.span_hints {
                let accepted = int(&take(&mut lines, 4)?)?;
                require((0..=reads).contains(&accepted), || {
                    format!("{accepted} accepted hints")
                })?;
                observed.push(accepted);
            }
            require(
                observed[0] == reads
                    && !(arm.plan == "mapped" && observed.get(1).is_some_and(|&n| n != 0)),
                || format!("span observations {observed:?}"),
            )?;
        }
        let metrics = ints(&take(&mut lines, 4)?)?;
        touched = metrics[0];
        preload = metrics[1..].to_vec();
        let expected = match order {
            "cold" => Some(0),
            "prefix" => preload.first().copied(),
            _ => Some(i128::from(known.size)),
        };
        require(
            Some(touched) == expected
                && preload.len() == PRELOAD_METRICS
                && preload[1] == i128::from(known.pages),
            || {
                format!(
                    "preload of {} bytes in {} pages reported {metrics:?}",
                    known.size, known.pages
                )
            },
        )?;
    }
    let (mut prefix, mut timing) = ([0, 0], Vec::new());
    if f.startup {
        if f.prefix && level > 0 {
            let &[bytes, ns] = ints(&take(&mut lines, 0)?)?.as_slice() else {
                return Err(io::Error::other("malformed prefix line"));
            };
            prefix = [bytes, ns];
        }
        timing = ints(&take(&mut lines, 3)?)?;
        let &[preloaded, warm_ns, process_ns, total_ns] = timing.as_slice() else {
            return Err(io::Error::other(format!("malformed timer line {timing:?}")));
        };
        let expected = if f.prefix {
            0
        } else {
            i128::from(known.size) * i128::from(level)
        };
        // The fifth remaining line is the group's count of `max` events.
        let pressed = if f.bounded {
            false
        } else {
            int(lines.get(4).map_or("", String::as_str))? != 0
        };
        require(
            preloaded == expected && warm_ns + process_ns == total_ns && !pressed,
            || "invalid timing or memory pressure".to_owned(),
        )?;
        timing.remove(0);
    }
    if f.values {
        let counters = if budgeted {
            let counters = split(&take(&mut lines, 3)?);
            let handled = counters
                .iter()
                .take(3)
                .map(|n| int(n))
                .sum::<io::Result<i128>>()?;
            require(handled == reads, || {
                format!("value cache counters {counters:?}")
            })?;
            counters
        } else {
            vec![String::new(); CACHE_COUNTERS]
        };
        details.extend(counters);
        if f.phase_change {
            details.push(if budgeted {
                take(&mut lines, 3)?
            } else {
                String::new()
            });
        }
    }
    if f.startup {
        details.push(level.to_string());
        details.extend(text(&timing));
    }
    if f.prefix {
        details.extend(text(&prefix));
    }
    details.extend(known.calibration);
    if f.handoff || f.advice {
        details.push(take(&mut lines, 3)?);
    }
    if f.warm {
        let line = |at: usize| int(lines.get(at).map_or("", String::as_str));
        if !f.sweep && (line(4)? != 0 || line(3)? >= i128::from(arm.cap)) {
            return Err(io::Error::other(
                "insufficient headroom for full-file warmup",
            ));
        }
        details.push(if f.orders {
            touched.to_string()
        } else {
            known.size.to_string()
        });
    }
    if let Step::Preload(order) = arm.step {
        details.push(order.to_owned());
        details.extend(text(&preload));
    }
    details.extend(text(&scheduled));
    details.extend(text(&observed));
    details.extend(known.sample.iter().cloned());
    require(lines.len() == REPORT_LINES && lines[KILLS] == "0", || {
        format!("unexpected report {lines:?}")
    })?;
    Ok((lines, details))
}

/// The two rows of a probe: columns of the open line, of one pass, the
/// group's counters, then the trailing columns.
pub fn rows(lead: &[String], lines: &[String], details: &[String]) -> Vec<Vec<String>> {
    [1, 2]
        .into_iter()
        .map(|pass| {
            let mut row = lead.to_vec();
            row.insert(2, pass.to_string());
            row.extend(split(&lines[0]));
            row.extend(split(&lines[pass]));
            row.extend(lines[3..].iter().cloned());
            row.extend(details.iter().cloned());
            row
        })
        .collect()
}

/// Store sizes for the placement choice: measured by the engine on a sample
/// of rows, or taken from the archived run. Returns the estimates and the
/// columns that describe a sample.
fn estimates(
    site: &Site,
    request: &Request,
    page: u64,
) -> io::Result<(BTreeMap<String, u64>, Vec<String>)> {
    if request.flags.sampled {
        let [rows, reserve] = &request.extra[..] else {
            return Err(usage(&ENTRY));
        };
        let mut words = site.pin.prefix();
        let page = page.to_string();
        words.extend(
            [
                request.rust.as_str(),
                "pc",
                "-",
                "estimate",
                rows,
                &page,
                reserve,
            ]
            .map(str::to_owned),
        );
        let line = Trial::new(&words[0]).args(&words[1..]).check()?.stdout;
        let &[dense, padded, ns] = ints(line.trim())?.as_slice() else {
            return Err(io::Error::other(format!("malformed estimate {line:?}")));
        };
        let sizes = [
            ("dense".to_owned(), cast::to_u64(dense)),
            ("mapped".to_owned(), cast::to_u64(padded)),
        ]
        .into();
        let sample = vec![
            rows.clone(),
            reserve.clone(),
            dense.to_string(),
            padded.to_string(),
            ns.to_string(),
        ];
        Ok((sizes, sample))
    } else if request.flags.placement {
        let sizes = Table::read(SIZES)?
            .rows()
            .map(|row| {
                (
                    row.get("plan").to_owned(),
                    cast::to_u64(row.int("db_bytes")),
                )
            })
            .collect();
        Ok((sizes, Vec::new()))
    } else {
        Ok((BTreeMap::new(), Vec::new()))
    }
}

/// The driver with its confinement given, so it can run without a cap.
///
/// # Errors
///
/// When a file or directory cannot be read or written, a child fails, or a report does not pass
/// [`digest`].
pub fn run_at(site: &Site, root: &Path, request: &Request) -> io::Result<()> {
    let f = &request.flags;
    require(!f.startup || site.timer.is_file(), || {
        format!(
            "{} is missing; build it with `cargo build --release --bins`",
            site.timer.display()
        )
    })?;
    let page = page_bytes();
    let catalog = Catalog::of(f);
    let (sizes, sample) = estimates(site, request, page)?;
    let cx = Context {
        request,
        catalog,
        page,
        estimates: sizes,
    };
    let pilot = if f.calibrated {
        Some(Table::read(PILOT)?)
    } else {
        None
    };
    let tmp = scratch(root)?;
    let mut out = csv(Path::new(&request.output), &f.header())?;
    let mut stores: BTreeMap<String, PathBuf> = BTreeMap::new();
    // Sizes the sampled placement has seen per layout; they must not vary.
    let mut seen: BTreeMap<String, u64> = BTreeMap::new();
    for (round, arms) in schedule(f, &cx.catalog.plans, &request.caps)?
        .into_iter()
        .enumerate()
    {
        // Every arm of a round reads the same deterministic trace.
        let second = f.second_seed(round);
        let mut generated = overlap(second, request.count);
        generated.extend(if f.batch {
            request.extra[..BATCH_COLUMNS].to_vec()
        } else {
            vec![String::new(); BATCH_COLUMNS]
        });
        let mut traces = BTreeMap::new();
        if f.locality {
            for trace in hot_traces(second, request.count, f.phase_change, f.ranges)? {
                let path = tmp.path().join(format!("{}.txt", trace.layout));
                fs::write(&path, &trace.text)?;
                traces.insert(trace.layout, (path, trace.details));
            }
        }
        for arm in &arms {
            let (trace, details) = match arm.layout {
                Some(layout) => {
                    let (path, details) = &traces[layout];
                    (Some(path.as_path()), details.clone())
                }
                None => (None, generated.clone()),
            };
            let name = cx.catalog.store(f, arm.plan, arm.cap);
            if !stores.contains_key(&name) {
                let directory = tmp.path().join(&name);
                fs::create_dir(&directory)?;
                let words = launch(&cx, arm.plan, "load", FIRST_SEED, None, arm.cap)?
                    .words(&directory, "load");
                let loaded = Trial::new(&words[0])
                    .args(&words[1..])
                    .limit(CHILD_LIMIT)
                    .check()?;
                // Whatever a load reports belongs on the terminal, not in a row.
                print!("{}", loaded.stdout);
                stores.insert(name.clone(), directory);
            }
            let directory = &stores[&name];
            let found = evict(directory)?;
            if f.placement {
                let fits = cx
                    .estimates
                    .get("mapped")
                    .is_some_and(|&bytes| bytes <= arm.cap);
                let layout = match arm.plan {
                    "auto-placement" if fits => "mapped",
                    "auto-placement" => "dense",
                    plan => plan,
                };
                let expected = if f.sampled {
                    Some(*seen.entry(layout.to_owned()).or_insert(found.bytes))
                } else {
                    cx.estimates.get(layout).copied()
                };
                require(expected == Some(found.bytes), || {
                    format!(
                        "{} holds {} bytes, expected {expected:?} for {layout}",
                        arm.plan, found.bytes
                    )
                })?;
            }
            require(found.after == 0, || {
                format!(
                    "{}: {} of {} pages still resident",
                    arm.plan, found.after, found.pages
                )
            })?;
            let labels: Vec<String> = arm
                .layout
                .map(str::to_owned)
                .into_iter()
                .chain(arm.step.label())
                .collect();
            println!(
                "{}",
                [
                    vec![round.to_string(), arm.plan.to_owned(), arm.cap.to_string()],
                    labels
                ]
                .concat()
                .join(" ")
            );
            let calibration = pilot
                .as_ref()
                .map(|pilot| costs(pilot, arm.plan, arm.cap, request.count));
            let mut launch = launch(&cx, arm.plan, "profile", second, trace, arm.cap)?;
            if arm.sorted {
                launch.switches.lead("PC_SORT_KEYS", 1);
            }
            if f.prefix && arm.step.level() > 0 {
                let scratch_bytes = block_bytes(directory)? * SCRATCH_BLOCKS;
                for (name, value) in warm_switches(f, arm, calibration.as_deref(), scratch_bytes) {
                    launch.switches.trail(name, value);
                }
            }
            let words = command(site, &cx, arm, &launch, directory);
            let report = Trial::new(&words[0])
                .args(&words[1..])
                .limit(CHILD_LIMIT)
                .check()?;
            let known = Expectation {
                arm,
                size: found.bytes,
                pages: found.pages,
                details,
                calibration,
                sample: &sample,
            };
            let lines = report.stdout.lines().map(str::to_owned).collect();
            let (lines, details) = digest(&cx, known, lines)?;
            let plan = if arm.sorted {
                format!("{}-sorted", arm.plan)
            } else {
                arm.plan.to_owned()
            };
            let lead = [
                plan,
                (round + 1).to_string(),
                request.probes.clone(),
                arm.cap.to_string(),
                found.bytes.to_string(),
                found.after.to_string(),
            ];
            for row in rows(&lead, &lines, &details) {
                out.row(&row)?;
            }
            out.flush()?;
        }
    }
    Ok(())
}

fn run(args: &[String]) -> io::Result<()> {
    let request = Request::parse(args)?;
    run_at(&Site::capped(&request.cpu)?, &scratch_root()?, &request)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::platform::{MemoryCap, Pin};

    fn request(caps: &str, tail: &[&str]) -> io::Result<Request> {
        let args: Vec<String> = ["rust", "native", "out.csv", caps, "128", "3"]
            .iter()
            .chain(tail)
            .map(|word| (*word).to_owned())
            .collect();
        Request::parse(&args)
    }

    fn context(request: &Request) -> Context<'_> {
        Context {
            request,
            catalog: Catalog::of(&request.flags),
            page: 4096,
            estimates: [("dense".to_owned(), 10), ("mapped".to_owned(), 20)].into(),
        }
    }

    #[test]
    fn options_imply_earlier_comparisons() {
        let ranges = request("64", &["--reverse-range"]).unwrap().flags;
        assert!(ranges.bounded && ranges.prefix && ranges.startup && ranges.values && ranges.fresh);
        assert!(!ranges.warm && !ranges.sweep && !ranges.calibrated);
        let merged = request("64", &["--merged", "preload"]).unwrap().flags;
        assert!(merged.span_hints && merged.spans && merged.orders && merged.sweep && merged.warm);
        assert!(!merged.gaps && !merged.batch_trace);
        assert!(request("64", &["--merged"]).is_err());
        assert!(request("64", &["--five-batch", "8"]).is_err());
        assert!(request("64", &["--nonsense"]).is_err());
        assert!(request("64", &["--fresh"]).is_err());
        assert!(request("64,64", &[]).is_err());
        assert!(request("64,0", &[]).is_err());
        assert!(request("64,128", &["--batch", "8", "4", "2"]).is_err());
        assert_eq!(
            request("64,128", &["--fresh"]).unwrap().caps,
            [64 << 20, 128 << 20]
        );
        let sampled = request("64", &["--sampled", "4096", "1"]).unwrap();
        assert!(sampled.flags.placement && sampled.flags.packing);
        assert_eq!(
            Catalog::of(&sampled.flags).plans,
            ["mapped", "dense", "auto-placement"]
        );
        assert!(sampled.flags.header().ends_with(",preloaded_bytes,sample_rows,reserve_bytes,dense_estimate,boundary_estimate,estimate_ns"));
    }

    #[test]
    fn seeds_differ_by_round_and_comparison() {
        let plain = Flags::default();
        assert_eq!(plain.second_seed(3), FIRST_SEED);
        let fresh = request("64,128", &["--fresh"]).unwrap().flags;
        // (17 + 0x9E3779B97F4A7C15) % 2**64
        assert_eq!(fresh.second_seed(0), 11_400_714_819_323_198_502);
        let pipeline = request("64", &["--pipeline-trace", "p"]).unwrap().flags;
        assert_eq!(
            pipeline.second_seed(0),
            0x9e37_79b9_7f4a_7c26 ^ 0x368 ^ 0x455
        );
        // sorted({(s:=(s*6364136223846793005+1)%2**64)>>46 ...}) from seed 17
        assert_eq!(
            keys(17, 3).into_iter().collect::<Vec<_>>(),
            [72364, 126_962, 226_756]
        );
        assert_eq!(overlap(17, 128), ["17", "128", "128", "128"]);
    }

    #[test]
    fn schedules_visit_every_position() {
        let plain = request("64", &[]).unwrap();
        let plans = Catalog::of(&plain.flags).plans;
        let rounds = schedule(&plain.flags, &plans, &plain.caps).unwrap();
        assert_eq!((rounds.len(), rounds[0].len()), (6, 6));
        assert_eq!(rounds[1][0].plan, "lmdb-random");
        let caps = request("64,128,256", &[]).unwrap();
        let rounds = schedule(&caps.flags, &plans, &caps.caps).unwrap();
        let cell = |a: &Arm| (a.plan, a.cap >> 20);
        assert_eq!(
            rounds[1].iter().map(cell).collect::<Vec<_>>()[..3],
            [("mapped", 128), ("pread", 128), ("mapped", 256)]
        );
        let bounded = request("64", &["--bounded-prefix"]).unwrap();
        let plans = Catalog::of(&bounded.flags).plans;
        let rounds = schedule(&bounded.flags, &plans, &bounded.caps).unwrap();
        assert_eq!((rounds.len(), rounds[0].len()), (6, 12));
        let first: Vec<_> = rounds[1][..4]
            .iter()
            .map(|a| (a.plan, a.layout.unwrap(), a.step))
            .collect();
        assert_eq!(
            first,
            [
                ("mapped", "scattered", Step::Warmed(0)),
                ("mapped", "scattered", Step::Warmed(2)),
                ("mapped", "scattered", Step::Warmed(1)),
                ("mapped", "clustered", Step::Warmed(0)),
            ]
        );
        let sweep = request("64,128", &["--preload-sweep"]).unwrap();
        let plans = Catalog::of(&sweep.flags).plans;
        let rounds = schedule(&sweep.flags, &plans, &sweep.caps).unwrap();
        let caps: Vec<_> = rounds[1][..4]
            .iter()
            .map(|a| (a.layout.unwrap(), a.cap >> 20))
            .collect();
        assert_eq!(
            caps,
            [
                ("scattered", 64),
                ("scattered", 128),
                ("clustered", 128),
                ("clustered", 64)
            ]
        );
        let sorted = request("64", &["--five-sort", "8", "4", "2"]).unwrap();
        let rounds = schedule(&sorted.flags, &[], &sorted.caps).unwrap();
        assert_eq!((rounds.len(), rounds[1].len()), (7, 14));
        assert!(rounds[1][0].sorted && !rounds[1][1].sorted && rounds[1][0].plan == "lmdb-random");
        assert!(
            schedule(
                &request("64,128,256", &["--five-capacity"]).unwrap().flags,
                &plans,
                &[1, 2, 3]
            )
            .is_err()
        );
    }

    #[test]
    fn switches_follow_the_plan() {
        let handoff = request("64", &["--handoff"]).unwrap();
        let cx = context(&handoff);
        let launch_of = |cx: &Context, plan: &str, mode: &str| {
            launch(cx, plan, mode, 5, Some(Path::new("/t/keys")), 800).unwrap()
        };
        let reserve = launch_of(&cx, "reserveTrim", "profile");
        assert_eq!(
            reserve.words(Path::new("/t/db"), "profile").join(" "),
            "/usr/bin/env PC_PROBES=128 PC_SECOND_SEED=5 PC_VALUE_CACHE=bypass PC_VALUE_ENTRIES=32768 \
             PC_LOCALITY_WINDOW=2048 PC_PAGE_SLOTS=16384 PC_PHASE=1 PC_REPEAT=32768 PC_HANDOFF=1 \
             PC_LIMIT=67108864 PC_RESERVE=50331648 PC_TRIM=1 PC_POINT_TRACE=/t/keys PC_LEAF_BYTES=4096 \
             PC_LEAF_BOUNDARY=4096 PC_PREDICT=1 PC_RANDOM=1 PC_PAGE_PREFIX=4096 PC_BINARY=1 PC_BORROW=1 \
             rust pc /t/db profile"
        );
        let gaps = request("64", &["--gap-budget", "preload"]).unwrap();
        let cx = context(&gaps);
        let load = launch_of(&cx, "budgeted", "load");
        assert_eq!(load.switches.get("PC_GAP_CAP"), Some("100"));
        assert_eq!(load.switches.get("PC_LEAF_BOUNDARY"), Some("4096"));
        let dense = launch_of(&cx, "dense", "profile");
        assert_eq!(
            (
                dense.switches.get("PC_LEAF_BOUNDARY"),
                dense.switches.get("PC_MAPPING")
            ),
            (None, Some("random"))
        );
        assert_eq!(cx.catalog.store(&gaps.flags, "budgeted", 1), "budgeted");
        let batch = request("64", &["--batch", "8", "4", "2"]).unwrap();
        let cx = context(&batch);
        let native = launch_of(&cx, "rocksdb", "profile");
        assert_eq!(
            (
                native.program.as_str(),
                native.switches.get("PC_BATCH_SIZE")
            ),
            ("native", Some("8"))
        );
        assert_eq!(cx.catalog.store(&batch.flags, "ahead", 1), "pread");
    }

    #[test]
    fn commands_nest_cap_shell_pin_and_wrappers() {
        let site = Site {
            cap: MemoryCap::Unbounded,
            pin: Pin::Cpus("3".into()),
            timer: "timer".into(),
        };
        let ranges = request("64", &["--reverse-range"]).unwrap();
        let cx = context(&ranges);
        let warmed = Arm {
            layout: Some("clustered"),
            step: Step::Warmed(1),
            ..arm("pread", 64 << 20)
        };
        let mut launch = launch(&cx, "pread", "profile", 5, None, 0).unwrap();
        for (name, value) in warm_switches(&ranges.flags, &warmed, None, 131_072) {
            launch.switches.trail(name, value);
        }
        let words = command(&site, &cx, &warmed, &launch, Path::new("/t/db"));
        assert_eq!(words[..2], ["bash", "-c"]);
        assert_eq!(
            words[3..11],
            ["probe", "67108864", "-", "taskset", "-c", "3", "timer", "-"]
        );
        let tail = words[words.len() - 7..].join(" ");
        assert_eq!(
            tail,
            "PC_WARM_TAIL=1 PC_WARM_LIMIT=16777216 PC_WARM_SCRATCH=131072 rust pc /t/db profile"
        );
        let orders = request("64", &["--orders", "preload"]).unwrap();
        let cx = context(&orders);
        let scanned = Arm {
            layout: Some("clustered"),
            step: Step::Preload("rotate"),
            ..arm("redb", 64 << 20)
        };
        let launch = super::launch(&cx, "redb", "profile", 5, None, 0).unwrap();
        let words = command(&site, &cx, &scanned, &launch, Path::new("/t/db"));
        assert_eq!(
            words[5..12],
            ["-", "taskset", "-c", "3", "preload", "/t/db", "rotate"]
        );
    }

    fn lines(text: &[&str]) -> Vec<String> {
        text.iter().map(|line| (*line).to_owned()).collect()
    }

    #[test]
    fn digests_reports() {
        let fixed = [
            "1,2",
            "10,11,12,13,14",
            "20,21,22,23,24",
            "900",
            "0",
            "0",
            "70",
        ];
        let plain = request("64", &[]).unwrap();
        let cx = context(&plain);
        let first = arm("redb", 64 << 20);
        let known = |arm, details: &[&str]| Expectation {
            arm,
            size: 1000,
            pages: 3,
            details: lines(details),
            calibration: None,
            sample: &[],
        };
        let (kept, details) = digest(
            &cx,
            known(&first, &["17", "5", "5", "5", "", "", ""]),
            lines(&fixed),
        )
        .unwrap();
        let lead = lines(&["redb", "1", "128", "67108864", "1000", "0"]);
        let rows = rows(&lead, &kept, &details);
        assert_eq!(
            rows[1].join(","),
            "redb,1,2,128,67108864,1000,0,1,2,20,21,22,23,24,900,0,0,70,17,5,5,5,,,"
        );
        let mut killed = lines(&fixed);
        killed[KILLS] = "1".into();
        assert!(digest(&cx, known(&first, &[]), killed).is_err());

        // A timed, self-warming probe of a value-cache plan.
        let bounded = request("64", &["--bounded-prefix"]).unwrap();
        let cx = context(&bounded);
        let warmed = Arm {
            layout: Some("clustered"),
            step: Step::Warmed(2),
            ..arm("pread", 64 << 20)
        };
        let report = lines(&[
            "4096,55",
            "1,2",
            "10,11,12,13,14",
            "20,21,22,23,24",
            "0,300,700,1000",
            "900",
            "3",
            "0",
            "70",
        ]);
        let (kept, details) = digest(&cx, known(&warmed, &["d"]), report.clone()).unwrap();
        assert_eq!(kept.len(), REPORT_LINES);
        assert_eq!(details.join(","), "d,,,,,,2,300,700,1000,4096,55");
        let mut skewed = report;
        skewed[4] = "0,300,700,1001".into();
        assert!(digest(&cx, known(&warmed, &["d"]), skewed).is_err());

        // A preload order with span observations and accepted hints.
        let merged = request("64", &["--merged", "preload"]).unwrap();
        let cx = context(&merged);
        let scanned = Arm {
            layout: Some("scattered"),
            step: Step::Preload("forward"),
            ..arm("span", 64 << 20)
        };
        let report = lines(&[
            "1,2",
            "10,11,12,13,14",
            "20,21,22,23,24",
            "44",
            "256,0,3,4",
            "100",
            "1000,9,3,0,0,5,6,7",
            "900",
            "0",
            "0",
            "70",
        ]);
        let trace = [
            "s",
            "1",
            "2",
            "3",
            "",
            "",
            "",
            "scattered",
            "hash",
            "4",
            "5",
        ];
        let (kept, details) = digest(&cx, known(&scanned, &trace), report).unwrap();
        assert_eq!(kept[3..], ["900", "0", "0", "70"]);
        assert_eq!(
            details.join(","),
            "s,1,2,3,,,,scattered,hash,4,5,,,,,,44,1000,forward,9,3,0,0,5,6,7,256,0,3,4,100"
        );
    }

    #[test]
    fn hot_traces_share_ranks_between_layouts() {
        let traces = hot_traces(7, 64, false, false).unwrap();
        assert_eq!(traces[0].details[1..4], traces[1].details[1..4]);
        assert_eq!(traces[0].details[9..], traces[1].details[9..]);
        assert_ne!(traces[0].text, traces[1].text);
        assert_eq!(traces[0].text.split(' ').count(), 128);
        let phased = hot_traces(7, 64, true, true).unwrap();
        // The changing trace keeps 56 reads in its own layout.
        let mirrored: Vec<u64> = phased[0]
            .text
            .split(' ')
            .map(|key| ROWS - 1 - key.parse::<u64>().unwrap())
            .collect();
        let plain: Vec<u64> = traces[0]
            .text
            .split(' ')
            .map(|key| key.parse().unwrap())
            .collect();
        assert_eq!(mirrored[..56], plain[..56]);
        assert_ne!(mirrored[56..], plain[56..]);
    }

    #[test]
    fn calibration_rounds_pilot_medians() {
        let pilot = Table::parse(
            "plan,warmed,read_ns,count,prefix_ns\npread,0,1000,8,0\npread,0,1004,8,0\npread,1,84,8,5\npread,1,100,8,6\nmapped,1,1,1,1\n",
        );
        // Medians 125.25 and 11.5 round to 125 and 12 (ties to even); setup 5.5 to 6.
        assert_eq!(costs(&pilot, "pread", 77, 128), "77,256,125,12,6");
    }
}
