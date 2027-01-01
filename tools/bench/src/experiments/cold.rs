//! Point reads from an evicted file cache, then again from a warm one.
//! Uses the `cold` example and its RocksDB and LMDB companion on fresh private files
//! below `TMPDIR`; Linux only, because only Linux evicts per file.
//!
//! One command line selects one comparison. A comparison is a list of arms;
//! each arm is a store loaded once and then read in every round, after its
//! files have been dropped from the page cache.
use super::{
    Entry,
    checked::{require, split},
    csv, measured,
};
use crate::cast;
use crate::{
    host::{LeafPolicy, Profile, cache::evict, profile},
    json::{self, Value},
    process::{Environment, Trial, scratch, scratch_root},
    schedule::rotated,
};
use std::{collections::BTreeSet, fs, io, path::Path, time::Duration};

pub const ENTRY: Entry = Entry {
    name: "cold",
    usage: "<rust-cold> <native-cold> <output.csv> [--leaf] [--repack] [--budget <policy>] [--baseline <rust-cold>] [--fragments] [--five-page] [--advice] [--align] [--layout-matrix] [--compare-layouts] [--prefixes] [--binary-values] [--compare-binary] [--compare-mapped] [--adaptive-prefetch] [--prefetch] [--mapped] [--borrow-leaf]",
    run,
};

/// Options without a value, by the name used in conflict checks.
const SWITCHES: [&str; 16] = [
    "leaf",
    "repack",
    "fragments",
    "five_page",
    "advice",
    "align",
    "layout_matrix",
    "compare_layouts",
    "prefixes",
    "binary_values",
    "compare_binary",
    "compare_mapped",
    "adaptive_prefetch",
    "prefetch",
    "mapped",
    "borrow_leaf",
];

const FIELDS: &str =
    "engine,run,pass,bytes,pages,before,after,total_ns,p50_ns,p99_ns,p999_ns,read_bytes";
/// The first pass reads evicted files, the second the pages the first cached.
const PASSES: [&str; 2] = ["cold", "repeat"];
/// Engines of the RocksDB and LMDB companion.
const NATIVE: [&str; 3] = ["lmdb", "rocksdb", "lmdb-random"];
/// Switches this driver assigns itself. A value left in the caller's shell
/// would change an arm, so all of them are removed before any is set.
const OWNED: [&str; 10] = [
    "PC_PAGE_PREFIX",
    "PC_BINARY",
    "PC_BORROW",
    "PC_MAPPING",
    "PC_WINDOW",
    "PC_ADAPT_HINT",
    "PC_LEAF_BYTES",
    "PC_PREDICT",
    "PC_RANDOM",
    "PC_LEAF_BOUNDARY",
];
/// A load writes and syncs a few hundred megabytes; five minutes is several
/// times the slowest archived engine.
const CHILD_LIMIT: Duration = Duration::from_secs(300);
/// Rounds by kind of comparison: a repack rewrites the whole store each
/// round, a two-arm leaf comparison needs more pairs than five engines need
/// rotations.
const REPACK_ROUNDS: usize = 3;
const LEAF_ROUNDS: usize = 7;
const ENGINE_ROUNDS: usize = 5;
/// Blocks of one rotation each: three for the layout matrix; a forward and
/// a reversed block for the layout comparisons, twice that when the arms
/// differ only in a prefetch heuristic.
const MATRIX_BLOCKS: usize = 3;
const LAYOUT_BLOCKS: usize = 2;
const ADAPTIVE_BLOCKS: usize = 4;
/// Rounds of the paired comparisons that have only two arms.
const PAIRED_ROUNDS: usize = 20;

fn invalid(message: &str) -> io::Error {
    io::Error::new(
        io::ErrorKind::InvalidInput,
        format!("lab run cold: error: {message}"),
    )
}

/// The command line as given.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Options {
    pub rust: String,
    pub native: String,
    pub output: String,
    /// Switches that are on.
    on: BTreeSet<&'static str>,
    pub budget: Option<String>,
    pub baseline: Option<String>,
}

impl Options {
    /// The options of a command line: three paths and any number of switches.
    ///
    /// # Errors
    ///
    /// On an unknown switch, a switch with a missing or unexpected value, or a number of paths
    /// other than three.
    pub fn parse(args: &[String]) -> io::Result<Self> {
        let mut options = Self::default();
        let mut positional = Vec::new();
        let mut words = args.iter();
        while let Some(word) = words.next() {
            let Some(option) = word.strip_prefix("--") else {
                positional.push(word.clone());
                continue;
            };
            let (name, inline) = match option.split_once('=') {
                Some((name, value)) => (name.replace('-', "_"), Some(value.to_owned())),
                None => (option.replace('-', "_"), None),
            };
            if let Some(switch) = SWITCHES.iter().find(|known| **known == name) {
                require(inline.is_none(), || format!("--{option} takes no value"))?;
                options.on.insert(switch);
            } else if name == "budget" || name == "baseline" {
                let value = inline
                    .or_else(|| words.next().cloned())
                    .ok_or_else(|| invalid(&format!("--{name}: expected one argument")))?;
                if name == "budget" {
                    options.budget = Some(value);
                } else {
                    options.baseline = Some(value);
                }
            } else {
                return Err(invalid(&format!("unrecognized arguments: {word}")));
            }
        }
        let [rust, native, output] = positional.try_into().map_err(|_| super::usage(&ENTRY))?;
        (options.rust, options.native, options.output) = (rust, native, output);
        Ok(options)
    }

    fn has(&self, switch: &str) -> bool {
        self.on.contains(switch)
    }

    /// True when any option outside `allowed` was given with a non-empty
    /// value. Most comparisons fix every other choice and accept no company.
    fn mixes(&self, allowed: &[&str]) -> bool {
        self.on.iter().any(|name| !allowed.contains(name))
            || (given(self.budget.as_deref()) && !allowed.contains(&"budget"))
            || (given(self.baseline.as_deref()) && !allowed.contains(&"baseline"))
    }
}

/// One comparison, resolved from the options.
#[derive(Clone, Debug, PartialEq)]
pub struct Plan {
    options: Options,
    /// Arm names in their base order; the name is the CSV `engine` column.
    pub engines: Vec<&'static str>,
    /// The leaf size policy recorded with the host, when the comparison
    /// sizes leaves.
    pub policy: Option<String>,
    pub rounds: usize,
    pub header: String,
}

impl Plan {
    /// The comparison the options select, with the switches each one implies.
    ///
    /// # Errors
    ///
    /// When the options combine comparisons that cannot run together, or leave out a switch another
    /// one needs.
    pub fn new(mut options: Options) -> io::Result<Self> {
        // Implied switches first: each wider comparison is a special case of
        // the layout comparison.
        if options.has("adaptive_prefetch") {
            options.on.insert("prefetch");
        }
        let standalone: [(&str, &[&str], bool); 3] = [
            ("prefetch", &["adaptive_prefetch", "prefetch"], true),
            ("compare_mapped", &["compare_mapped"], true),
            ("mapped", &["mapped"], false),
        ];
        let later: [(&str, &[&str], bool); 4] = [
            ("borrow_leaf", &["borrow_leaf"], false),
            ("compare_binary", &["compare_binary"], true),
            ("binary_values", &["binary_values"], false),
            ("prefixes", &["prefixes"], false),
        ];
        for (switch, allowed, layouts) in standalone.into_iter().chain(later) {
            if options.has(switch) {
                if options.mixes(allowed) {
                    return Err(invalid(&format!(
                        "--{} is standalone",
                        switch.replace('_', "-")
                    )));
                }
                if layouts {
                    options.on.insert("compare_layouts");
                }
            }
        }
        let o = |switch| options.has(switch);
        let checks = [
            (
                o("compare_layouts")
                    && options.mixes(&[
                        "compare_layouts",
                        "compare_binary",
                        "compare_mapped",
                        "adaptive_prefetch",
                        "prefetch",
                    ]),
                "--compare-layouts is standalone",
            ),
            (
                o("layout_matrix")
                    && (o("align")
                        || o("advice")
                        || o("five_page")
                        || given(options.baseline.as_deref())),
                "--layout-matrix cannot be combined with another comparison",
            ),
            (
                o("align")
                    && (o("advice")
                        || o("five_page")
                        || o("repack")
                        || given(options.baseline.as_deref())),
                "--align requires ordinary point reads",
            ),
            (
                o("advice")
                    && (o("five_page") || o("repack") || given(options.baseline.as_deref())),
                "--advice requires point reads without --five-page",
            ),
            (
                o("five_page")
                    && (o("leaf")
                        || given(options.budget.as_deref())
                        || o("repack")
                        || given(options.baseline.as_deref())),
                "--five-page is a standalone comparison",
            ),
            (
                o("fragments") && !given(options.baseline.as_deref()),
                "--fragments requires --baseline",
            ),
        ];
        if let Some((_, message)) = checks.into_iter().find(|(broken, _)| *broken) {
            return Err(invalid(message));
        }
        let repack = o("repack");
        let leaf = o("layout_matrix")
            || o("align")
            || o("advice")
            || o("leaf")
            || repack
            || options.budget.is_some();
        let mut policy = leaf.then(|| options.budget.clone().unwrap_or_else(|| "os-page".into()));
        let mut engines: Vec<&str> = if leaf {
            vec!["pc", "budget"]
        } else {
            vec!["pc", "redb", "lmdb", "sqlite", "rocksdb"]
        };
        if o("layout_matrix") {
            engines = vec!["packed", "aligned", "predict", "both"];
        }
        if o("align") {
            engines = vec!["packed", "aligned"];
        }
        if o("advice") {
            engines = vec!["normal", "random"];
        }
        if o("five_page") {
            policy = Some("os-page".into());
            engines[0] = "budget";
        }
        if given(options.baseline.as_deref()) {
            if !repack {
                return Err(invalid("--baseline requires --repack"));
            }
            engines = vec!["bisect", if o("fragments") { "fragments" } else { "hint" }];
        }
        // From here on every comparison sizes leaves to the OS page.
        let paged: [(&str, &[&'static str]); 8] = [
            (
                "compare_layouts",
                &[
                    "pc",
                    "lmdb",
                    "packed",
                    "redb",
                    "aligned",
                    "sqlite",
                    "both",
                    "rocksdb",
                    "lmdb-random",
                ],
            ),
            (
                "compare_binary",
                &[
                    "pc",
                    "lmdb",
                    "vec",
                    "redb",
                    "binary",
                    "sqlite",
                    "both",
                    "rocksdb",
                    "lmdb-random",
                ],
            ),
            ("prefixes", &["fixed", "boundary"]),
            ("binary_values", &["vec", "binary"]),
            ("borrow_leaf", &["owned", "borrowed"]),
            ("mapped", &["pread", "mapped"]),
            (
                "compare_mapped",
                &[
                    "binary",
                    "lmdb",
                    "pread",
                    "redb",
                    "normal-map",
                    "sqlite",
                    "random-map",
                    "rocksdb",
                    "lmdb-random",
                ],
            ),
            (
                "prefetch",
                &["normal-map", "random-map", "hint4", "hint16", "hint64"],
            ),
        ];
        for (switch, arms) in paged {
            if o(switch) {
                policy = Some("os-page".into());
                engines = arms.to_vec();
            }
        }
        if o("adaptive_prefetch") {
            engines = vec!["never", "always", "paired4", "paired8", "phase"];
        }
        let mut rounds = if repack {
            REPACK_ROUNDS
        } else if leaf {
            LEAF_ROUNDS
        } else {
            ENGINE_ROUNDS
        };
        if o("layout_matrix") {
            // Every layout occupies every position once per block.
            rounds = engines.len() * if repack { 1 } else { MATRIX_BLOCKS };
        }
        if o("compare_layouts") {
            let blocks = if o("adaptive_prefetch") {
                ADAPTIVE_BLOCKS
            } else {
                LAYOUT_BLOCKS
            };
            rounds = engines.len() * blocks;
        }
        if o("prefixes") || o("binary_values") || o("borrow_leaf") || o("mapped") {
            rounds = PAIRED_ROUNDS;
        }
        let mut header = FIELDS.to_owned();
        if o("prefetch") {
            // A prefetch arm times batches of reads, not single reads.
            header = header.replace("_ns,p", "_ns,batch_p");
        }
        if o("adaptive_prefetch") {
            header += ",hint_batches,minor_faults,major_faults";
        }
        if repack {
            header += ",update_ns,compact_ns";
        }
        if o("compare_layouts") {
            header += ",open_ns,open_bytes";
        }
        Ok(Self {
            options,
            engines,
            policy,
            rounds,
            header,
        })
    }

    fn has(&self, switch: &str) -> bool {
        self.options.has(switch)
    }

    /// The arm order of round `round`: a rotation, reversed in every second
    /// block of the layout comparisons so that neighbours swap sides.
    pub fn order(&self, round: usize) -> Vec<&'static str> {
        let count = self.engines.len();
        let mut order = rotated(&self.engines, round % count);
        if self.has("compare_layouts") && (round / count) % 2 == 1 {
            order.reverse();
        }
        order
    }

    /// The mode of the measured read.
    pub fn read_mode(&self) -> &'static str {
        if self.has("compare_layouts") {
            "profile"
        } else if self.has("repack") {
            "updated"
        } else {
            "read"
        }
    }
}

fn given(value: Option<&str>) -> bool {
    value.is_some_and(|v| !v.is_empty())
}

/// Which executable runs an arm.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Program {
    Rust,
    Native,
    /// The second Rust build of a two-build comparison.
    Baseline,
}

/// How one arm is started: the program, the engine name it is given and the
/// switches set for it.
#[derive(Clone, Debug, PartialEq)]
pub struct Launch {
    pub program: Program,
    pub engine: &'static str,
    pub switches: Vec<(&'static str, String)>,
}

/// Translate an arm name into a launch. Most arms are the `pc` engine under
/// different switches; the name is rewritten in stages, from the most
/// specific comparison to the generic leaf options. `page` is the host's
/// page size and `leaf` the resolved leaf budget.
///
/// # Errors
///
/// When the arm sizes its leaves and `leaf` is `None`.
pub fn launch(
    plan: &Plan,
    arm: &'static str,
    mode: &str,
    page: u64,
    leaf: Option<u64>,
) -> io::Result<Launch> {
    let o = |switch| plan.has(switch);
    let mut program = if NATIVE.contains(&arm) {
        Program::Native
    } else {
        Program::Rust
    };
    let mut engine = arm;
    let mut switches: Vec<(&'static str, String)> = Vec::new();
    let mut set = |name: &'static str, value: String| {
        switches.retain(|(known, _)| *known != name);
        switches.push((name, value));
    };
    let on = || "1".to_owned();
    if o("adaptive_prefetch") {
        set("PC_ADAPT_HINT", engine.to_owned());
    }
    if o("prefetch") && mode != "load" {
        let window = engine.strip_prefix("hint").unwrap_or("0");
        set("PC_WINDOW", window.to_owned());
        engine = if engine == "normal-map" {
            "normal-map"
        } else {
            "random-map"
        };
    } else if o("prefetch") {
        engine = "random-map";
    }
    if (o("prefetch") || o("compare_mapped"))
        && ["pread", "normal-map", "random-map"].contains(&engine)
    {
        set("PC_BORROW", on());
        if engine != "pread" {
            set(
                "PC_MAPPING",
                if engine == "normal-map" {
                    "normal".to_owned()
                } else {
                    on()
                },
            );
        }
        engine = "binary";
    }
    if o("mapped") {
        if engine == "mapped" {
            set("PC_MAPPING", on());
        }
        set("PC_BORROW", on());
        engine = "binary";
    }
    if o("borrow_leaf") {
        if engine == "borrowed" {
            set("PC_BORROW", on());
        }
        engine = "binary";
    }
    if o("mapped")
        || o("borrow_leaf")
        || o("binary_values")
        || ((o("prefetch") || o("compare_mapped") || o("compare_binary"))
            && ["vec", "binary"].contains(&engine))
    {
        if engine == "binary" {
            set("PC_BINARY", on());
        }
        set("PC_PAGE_PREFIX", page.to_string());
        engine = "both";
    }
    if o("prefixes") {
        if engine == "boundary" {
            set("PC_PAGE_PREFIX", page.to_string());
        }
        engine = "both";
    }
    if ["aligned", "both"].contains(&engine) {
        set("PC_LEAF_BOUNDARY", page.to_string());
    }
    if ["random", "packed", "aligned", "predict", "both"].contains(&engine) {
        set("PC_RANDOM", on());
    }
    if ["hint", "predict", "both"].contains(&engine) {
        set("PC_PREDICT", on());
    }
    if engine == "bisect" {
        program = Program::Baseline;
    }
    if [
        "budget",
        "bisect",
        "hint",
        "fragments",
        "normal",
        "random",
        "packed",
        "aligned",
        "predict",
        "both",
    ]
    .contains(&engine)
    {
        engine = "pc";
        let leaf =
            leaf.ok_or_else(|| io::Error::other(format!("arm {arm} needs a leaf budget")))?;
        set("PC_LEAF_BYTES", leaf.to_string());
    }
    Ok(Launch {
        program,
        engine,
        switches,
    })
}

/// The host record written beside the results, in the archive's layout.
pub fn host_record(host: &Profile, policy: Option<&str>, leaf: Option<u64>) -> Value {
    let int = |n: u64| Value::Int(cast::to_i64(n));
    let text = |s: &str| Value::Text(s.to_owned());
    Value::Object(vec![
        ("os".into(), text(&host.os)),
        ("kernel".into(), text(&host.kernel)),
        ("arch".into(), text(&host.arch)),
        (
            "affinity".into(),
            Value::List(host.affinity.iter().map(|&cpu| int(cpu as u64)).collect()),
        ),
        (
            "sysfs_line_bytes".into(),
            Value::Object(
                host.line_bytes
                    .iter()
                    .map(|(cpu, sizes)| {
                        (
                            cpu.to_string(),
                            Value::List(sizes.iter().map(|&n| int(n)).collect()),
                        )
                    })
                    .collect(),
            ),
        ),
        ("sysconf_page_bytes".into(), int(host.page_bytes)),
        ("statvfs_block_bytes".into(), int(host.block_bytes)),
        ("leaf_policy".into(), policy.map_or(Value::Null, text)),
        ("leaf_bytes".into(), leaf.map_or(Value::Null, int)),
    ])
}

fn run(args: &[String]) -> io::Result<()> {
    let plan = Plan::new(Options::parse(args)?)?;
    let options = &plan.options;
    let root = scratch_root()?;
    let root = scratch(&root)?;
    let mut out = csv(Path::new(&options.output), &plan.header)?;
    let host = profile(root.path())?;
    let leaf = match &plan.policy {
        Some(policy) => Some(
            LeafPolicy::parse(policy)
                .and_then(|policy| policy.bytes(host.page_bytes, host.block_bytes))
                .map_err(io::Error::other)?,
        ),
        None => None,
    };
    let record = host_record(&host, plan.policy.as_deref(), leaf);
    fs::write(
        format!("{}.host.json", options.output),
        json::dumps(&record) + "\n",
    )?;
    let base = OWNED
        .iter()
        .fold(Environment::inherited(), |env, name| env.without(name));
    let invoke = |arm: &'static str, directory: &Path, mode: &str| -> io::Result<String> {
        let launch = launch(&plan, arm, mode, host.page_bytes, leaf)?;
        let program = match launch.program {
            Program::Rust => &options.rust,
            Program::Native => &options.native,
            Program::Baseline => options
                .baseline
                .as_ref()
                .expect("bisect implies a baseline"),
        };
        let env = launch
            .switches
            .iter()
            .fold(base.clone(), |env, (name, value)| env.with(name, value));
        let trial = Trial::new(program)
            .arg(launch.engine)
            .arg(directory)
            .arg(mode)
            .env(&env)
            .limit(CHILD_LIMIT);
        measured(&trial)
    };
    let repack = plan.has("repack");
    for &arm in &plan.engines {
        let directory = root.path().join(arm);
        fs::create_dir(&directory)?;
        println!("load {arm}");
        if !repack {
            invoke(arm, &directory, "load")?;
        }
    }
    for round in 0..plan.rounds {
        for arm in plan.order(round) {
            let mut directory = root.path().join(arm);
            let mut extra = Vec::new();
            if repack {
                // Each round repacks into a fresh store of its own.
                directory = directory.join(round.to_string());
                fs::create_dir(&directory)?;
                extra = split(invoke(arm, &directory, "repack")?.trim());
            }
            let found = evict(&directory)?;
            println!(
                "{round} {arm} ({}, {}, {}, {})",
                found.bytes, found.pages, found.before, found.after
            );
            let report = invoke(arm, &directory, plan.read_mode())?;
            let mut passes: Vec<&str> = report.lines().collect();
            if plan.has("compare_layouts") {
                require(found.after == 0, || "file pages still resident".to_owned())?;
                require(!passes.is_empty(), || format!("{arm} printed nothing"))?;
                extra = split(passes.remove(0));
                require(extra.len() == 2, || {
                    format!("{arm}: expected open time and bytes, got {extra:?}")
                })?;
            }
            for (pass, line) in PASSES.iter().zip(&passes) {
                let mut row = vec![arm.to_owned(), (round + 1).to_string(), (*pass).to_owned()];
                row.extend(
                    [found.bytes, found.pages, found.before, found.after].map(|n| n.to_string()),
                );
                row.extend(split(line));
                row.extend(extra.iter().cloned());
                out.row(&row)?;
            }
            require(passes.len() == PASSES.len(), || {
                format!(
                    "{arm}: expected {} passes, got {}",
                    PASSES.len(),
                    passes.len()
                )
            })?;
            out.flush()?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn plan(flags: &[&str]) -> io::Result<Plan> {
        let args: Vec<String> = ["rust", "native", "out.csv"]
            .iter()
            .chain(flags)
            .map(|s| (*s).to_owned())
            .collect();
        Plan::new(Options::parse(&args)?)
    }

    #[test]
    fn resolves_comparisons() {
        let five = plan(&[]).unwrap();
        assert_eq!(five.engines, ["pc", "redb", "lmdb", "sqlite", "rocksdb"]);
        assert_eq!(
            (five.rounds, five.policy.clone(), five.read_mode()),
            (5, None, "read")
        );
        assert_eq!(five.header, FIELDS);
        let leaf = plan(&["--budget", "8192"]).unwrap();
        assert_eq!(
            (leaf.engines.clone(), leaf.rounds),
            (vec!["pc", "budget"], 7)
        );
        assert_eq!(leaf.policy.as_deref(), Some("8192"));
        let adaptive = plan(&["--adaptive-prefetch"]).unwrap();
        assert_eq!((adaptive.rounds, adaptive.read_mode()), (20, "profile"));
        assert!(
            adaptive.header.contains(
                "total_ns,batch_p50_ns,batch_p99_ns,batch_p999_ns,read_bytes,hint_batches"
            )
        );
        assert!(adaptive.header.ends_with(",open_ns,open_bytes"));
        let layouts = plan(&["--compare-layouts"]).unwrap();
        assert_eq!(layouts.rounds, 18);
        assert_eq!(layouts.order(1)[0], "lmdb");
        assert_eq!(layouts.order(10)[8], "lmdb");
        let repack = plan(&["--repack", "--baseline=old", "--fragments"]).unwrap();
        assert_eq!(
            (repack.engines.clone(), repack.rounds),
            (vec!["bisect", "fragments"], 3)
        );
        assert!(repack.header.ends_with("read_bytes,update_ns,compact_ns"));
        for bad in [
            &["--mapped", "--leaf"][..],
            &["--fragments"],
            &["--baseline", "old"],
            &["--five-page", "--leaf"],
            &["--align", "--advice"],
            &["--prefetch", "--compare-mapped"],
            &["--unknown"],
        ] {
            assert!(plan(bad).is_err(), "{bad:?}");
        }
    }

    #[test]
    fn translates_arms_into_switches() {
        let prefetch = plan(&["--prefetch"]).unwrap();
        let hint = launch(&prefetch, "hint16", "profile", 4096, Some(4096)).unwrap();
        assert_eq!((hint.program, hint.engine), (Program::Rust, "pc"));
        let names: Vec<_> = hint
            .switches
            .iter()
            .map(|(n, v)| format!("{n}={v}"))
            .collect();
        assert_eq!(
            names,
            [
                "PC_WINDOW=16",
                "PC_BORROW=1",
                "PC_MAPPING=1",
                "PC_BINARY=1",
                "PC_PAGE_PREFIX=4096",
                "PC_LEAF_BOUNDARY=4096",
                "PC_RANDOM=1",
                "PC_PREDICT=1",
                "PC_LEAF_BYTES=4096"
            ]
        );
        let load = launch(&prefetch, "normal-map", "load", 4096, Some(4096)).unwrap();
        assert!(!load.switches.iter().any(|(n, _)| *n == "PC_WINDOW"));
        let five = plan(&[]).unwrap();
        let lmdb = launch(&five, "lmdb", "read", 4096, None).unwrap();
        assert_eq!(
            (lmdb.program, lmdb.engine, lmdb.switches.len()),
            (Program::Native, "lmdb", 0)
        );
        let repack = plan(&["--repack", "--baseline", "old"]).unwrap();
        let bisect = launch(&repack, "bisect", "repack", 4096, Some(4096)).unwrap();
        assert_eq!((bisect.program, bisect.engine), (Program::Baseline, "pc"));
        assert!(launch(&five, "budget", "read", 4096, None).is_err());
    }

    #[test]
    fn host_record_has_the_archived_layout() {
        let host = Profile {
            os: "Linux".into(),
            kernel: "6.1.0".into(),
            arch: "x86_64".into(),
            affinity: vec![3],
            line_bytes: [(3, vec![64])].into(),
            page_bytes: 4096,
            block_bytes: 4096,
        };
        let text = json::dumps(&host_record(&host, Some("os-page"), Some(4096)));
        assert!(text.starts_with("{\n  \"os\": \"Linux\",\n  \"kernel\": \"6.1.0\""));
        assert!(text.ends_with("\"leaf_policy\": \"os-page\",\n  \"leaf_bytes\": 4096\n}"));
        let none = json::dumps(&host_record(&host, None, None));
        assert!(none.ends_with("\"leaf_policy\": null,\n  \"leaf_bytes\": null\n}"));
    }
}
