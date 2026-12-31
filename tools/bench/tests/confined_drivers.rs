//! The capped drivers end to end with a stand-in engine and the unconfined
//! strategies: no systemd, no pinning, no privileges. What is checked is the
//! driver's own work: the schedule it runs, the command lines the engine
//! receives, the report it parses and the table it writes.
#![cfg(target_os = "linux")]
use persist_bench::{
    experiments::{confined::Site, pressure, rotated_warm},
    host::cache::evict,
    platform::{MemoryCap, Pin},
    table::Table,
};
use std::{
    fs,
    os::unix::fs::PermissionsExt,
    path::{Path, PathBuf},
};

/// An engine that loads one file and answers a probe with fixed numbers. It
/// appends the mode and the trace it was given to `calls` beside itself.
const ENGINE: &str = r#"#!/bin/sh
dir=$2 mode=$3
echo "$1 $mode ${PC_POINT_TRACE:+traced} ${PC_ROTATE-}" >> "$(dirname "$0")/calls"
if [ "$mode" = load ]; then head -c 3000000 /dev/zero > "$dir/pages.0"; exit 0; fi
if [ -n "${PC_WARM_SCRATCH-}" ]; then echo "3000000,5"; echo "733,1,1,0"; fi
echo "11,22"
echo "100,1,2,3,4"
echo "200,5,6,7,8"
"#;

fn workspace(name: &str) -> PathBuf {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(&root).unwrap();
    fs::write(root.join("engine"), ENGINE).unwrap();
    fs::set_permissions(root.join("engine"), fs::Permissions::from_mode(0o755)).unwrap();
    root
}

/// Eviction needs a filesystem that drops clean pages on request. A build
/// directory in memory cannot, and the drivers rightly refuse to run there.
fn evictable(root: &Path) -> bool {
    let probe = root.join("probe");
    fs::create_dir_all(&probe).unwrap();
    fs::write(probe.join("data"), vec![1u8; 1 << 16]).unwrap();
    let clean = evict(&probe).unwrap().after == 0;
    fs::remove_dir_all(&probe).unwrap();
    if !clean {
        eprintln!("skipped: {} keeps evicted pages resident", root.display());
    }
    clean
}

fn site() -> Site {
    Site {
        cap: MemoryCap::Unbounded,
        pin: Pin::Inherited,
        timer: env!("CARGO_BIN_EXE_timed_probe").into(),
    }
}

fn words(root: &Path, tail: &[&str]) -> Vec<String> {
    let engine = root.join("engine").to_string_lossy().into_owned();
    let output = root.join("out.csv").to_string_lossy().into_owned();
    [engine.as_str(), engine.as_str(), output.as_str()]
        .iter()
        .chain(tail)
        .map(|word| (*word).to_owned())
        .collect()
}

#[test]
fn pressure_times_cold_and_preloaded_probes() {
    let root = workspace("pressure");
    if !evictable(&root) {
        return;
    }
    let request = pressure::Request::parse(&words(&root, &["64", "32", "0", "--startup"])).unwrap();
    pressure::run_at(&site(), &root, &request).unwrap();
    let table = Table::read(root.join("out.csv")).unwrap();
    // Six rounds of six plans, two layouts, cold and preloaded, two passes.
    assert_eq!(table.rows.len(), 6 * 6 * 2 * 2 * 2);
    assert!(
        table
            .header
            .ends_with(&["warmed", "warmup_ns", "process_ns", "total_ns"].map(String::from))
    );
    for row in table.rows() {
        let pass = if row.get("pass") == "1" { "100" } else { "200" };
        assert_eq!((row.get("open_ns"), row.get("read_ns")), ("11", pass));
        assert_eq!((row.get("db_bytes"), row.get("oom_kill")), ("3000000", "0"));
        // The driver has already required the timer's preload to cover the
        // whole store in warmed probes and nothing in cold ones.
        assert_eq!(
            row.int("warmup_ns") + row.int("process_ns"),
            row.int("total_ns")
        );
    }
    let warmed = table.rows().filter(|row| row.get("warmed") == "1").count();
    assert_eq!(warmed, table.rows.len() / 2);
    let calls = fs::read_to_string(root.join("calls")).unwrap();
    // The `pc` plans share one store; each other engine loads its own.
    assert_eq!(
        calls.lines().filter(|line| line.contains(" load ")).count(),
        5
    );
    assert_eq!(
        calls
            .lines()
            .filter(|line| line.contains("profile traced"))
            .count(),
        144
    );
}

#[test]
fn rotated_warm_alternates_scan_orders() {
    let root = workspace("rotated");
    if !evictable(&root) {
        return;
    }
    let args = words(&root, &[]);
    rotated_warm::run_at(
        &site(),
        &root,
        &args[0],
        &args[2],
        "64",
        &rotated_warm::Variant::Plain,
    )
    .unwrap();
    let table = Table::read(root.join("out.csv")).unwrap();
    assert_eq!(table.rows.len(), 12 * 2 * 2 * 2);
    let first = table.rows().next().unwrap();
    assert_eq!(
        (first.get("hot"), first.get("plan"), first.get("bytes")),
        ("high", "rotate", "3000000")
    );
    assert!(
        table
            .rows()
            .all(|row| row.int("total_ns") > row.int("warm_ns"))
    );
    // One trace per seed and side, shared by both scan orders.
    let digests: std::collections::BTreeSet<&str> =
        table.rows().map(|row| row.get("sha256")).collect();
    assert_eq!(digests.len(), 24);
    let calls = fs::read_to_string(root.join("calls")).unwrap();
    let band = first.get("band");
    assert_eq!(
        calls
            .lines()
            .filter(|line| line.ends_with(&format!("traced {band}")))
            .count(),
        24
    );
    assert_eq!(
        calls
            .lines()
            .filter(|line| line.ends_with("traced 0"))
            .count(),
        24
    );
}
