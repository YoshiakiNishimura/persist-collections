//! Runs the RocksDB and LMDB programs against the real libraries with small
//! inputs. Each program checks every value it reads and the state it finds
//! after reopening, so a successful exit is the result under test; the
//! assertions here add the shape of what was printed.
#![cfg(feature = "native-engines")]

use persist_bench::cast;
use std::{
    io::Write,
    process::{Command, Output, Stdio},
};

const ENGINES: [&str; 2] = ["lmdb", "rocksdb"];

/// The programs under test, built by Cargo for this test.
fn program(name: &str) -> &'static str {
    match name {
        "five_native" => env!("CARGO_BIN_EXE_five_native"),
        "cold_native" => env!("CARGO_BIN_EXE_cold_native"),
        "mixed_reads_native" => env!("CARGO_BIN_EXE_mixed_reads_native"),
        "contend_native" => env!("CARGO_BIN_EXE_contend_native"),
        "register_native" => env!("CARGO_BIN_EXE_register_native"),
        "blob_patch_native" => env!("CARGO_BIN_EXE_blob_patch_native"),
        _ => panic!("unknown program {name}"),
    }
}

fn run(name: &str, args: &[&str], envs: &[(&str, &str)], input: &[u8]) -> Output {
    let mut child = Command::new(program(name))
        .args(args)
        .envs(envs.iter().copied())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("start");
    child
        .stdin
        .take()
        .expect("stdin")
        .write_all(input)
        .expect("write input");
    child.wait_with_output().expect("wait")
}

/// The printed lines of a successful run, each split into numbers.
fn numbers(name: &str, args: &[&str], envs: &[(&str, &str)], input: &[u8]) -> Vec<Vec<u64>> {
    let output = run(name, args, envs, input);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{name} {args:?}: {stderr}");
    let text = String::from_utf8(output.stdout).expect("text output");
    let field = |field: &str| field.parse().unwrap_or_else(|_| panic!("{name}: {text}"));
    text.lines()
        .map(|line| line.split(',').map(field).collect())
        .collect()
}

fn shape(rows: &[Vec<u64>]) -> Vec<usize> {
    rows.iter().map(Vec::len).collect()
}

/// A deterministic stream of 64-bit numbers.
fn stream(mut state: u64) -> impl FnMut() -> u64 {
    move || {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        state >> 11
    }
}

#[test]
fn five_runs_every_mode() {
    for engine in ENGINES {
        // A fresh database directory for each mode.
        let dir = |_mode: &str| {
            let dir = tempfile::tempdir().unwrap();
            (dir.path().to_str().unwrap().to_owned(), dir)
        };
        let (path, _keep) = dir("scan");
        assert_eq!(
            shape(&numbers("five_native", &[engine, &path, "0"], &[], b"")),
            [3]
        );
        let (path, _keep) = dir("update");
        assert_eq!(
            shape(&numbers("five_native", &[engine, &path, "128"], &[], b"")),
            [5]
        );
        let (path, _keep) = dir("insert");
        let detail = [("PC_INSERT_DETAIL", "1"), ("PC_GROUP_READS", "9")];
        let rows = numbers(
            "five_native",
            &[engine, &path, "128", "insert"],
            &detail,
            b"",
        );
        // A header, eight group commits and eight read batches.
        assert_eq!(shape(&rows), [&[3][..], &[1; 16]].concat());
        let (path, _keep) = dir("mixed");
        assert_eq!(
            shape(&numbers("five_native", &[engine, &path, "9"], &[], b"")),
            [6]
        );
        let (path, _keep) = dir("pinned");
        let rows = numbers("five_native", &[engine, &path, "16", "pinned"], &[], b"");
        assert_eq!(shape(&rows), [&[1][..], &[4; 128]].concat());
        let (path, _keep) = dir("points");
        let mut next = stream(7);
        let trace: Vec<String> = (0..128 * 20)
            .map(|_| (next() % 16384).to_string())
            .collect();
        let trace = trace.join(" ");
        let rows = numbers(
            "five_native",
            &[engine, &path, "19", "points"],
            &[],
            trace.as_bytes(),
        );
        assert_eq!(shape(&rows), [&[2][..], &[21; 128]].concat());
    }
}

#[test]
fn five_rejects_what_the_trace_does_not_define() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().to_str().unwrap();
    for args in [
        &["sled", path, "1"][..],
        &["lmdb", path, "7"],
        &["lmdb", path, "9", "insert"],
    ] {
        assert!(
            !run("five_native", args, &[], b"").status.success(),
            "{args:?}"
        );
    }
}

#[test]
fn mixed_reads_loads_and_queries() {
    for engine in ENGINES {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().to_str().unwrap();
        assert!(numbers("mixed_reads_native", &[engine, path, "0", "8"], &[], b"").is_empty());
        let rows = numbers("mixed_reads_native", &[engine, path, "7", "8"], &[], b"");
        assert_eq!(rows.len(), 8192);
        assert!(
            rows.iter()
                .all(|row| row.len() == 3 && (row[0] == 1 || row[0] == 32))
        );
        let cold = [("COLD_RANGES", "1"), ("RANGE_VARIABLE", "1")];
        let rows = numbers("mixed_reads_native", &[engine, path, "7", "8"], &cold, b"");
        let widths: Vec<u64> = rows.iter().map(|row| row[0]).collect();
        assert_eq!(widths, [8, 32, 128].repeat(44)[..130]);
        let sweep = [("RANGE_SWEEP", "1")];
        assert_eq!(
            numbers("mixed_reads_native", &[engine, path, "7", "8"], &sweep, b"").len(),
            2560
        );
    }
}

#[test]
fn contended_increments_are_all_applied() {
    // Each run checks the final counters and, for range modes, that the sums
    // the clients saw form one serial order.
    for engine in ["lmdb", "rocksdb", "mutex"] {
        for (mode, clients) in [
            ("hot", "4"),
            ("disjoint", "8"),
            ("shared", "4"),
            ("partition", "1"),
        ] {
            let dir = tempfile::tempdir().unwrap();
            let path = dir.path().to_str().unwrap();
            let pinned = [
                ("PC_PIN", "1"),
                ("PC_RANGE_WIDTH", "16"),
                ("PC_STREAM", "1"),
            ];
            let rows = numbers(
                "contend_native",
                &[engine, path, mode, clients],
                &pinned,
                b"",
            );
            assert_eq!(shape(&rows), [5], "{engine} {mode}");
            let [_, retries, median, _, slowest] = rows[0][..] else {
                unreachable!()
            };
            assert!(median <= slowest);
            if engine != "rocksdb" || clients == "1" || mode == "disjoint" || mode == "partition" {
                assert_eq!(
                    retries, 0,
                    "{engine} {mode}: only optimistic clients on one key retry"
                );
            }
        }
    }
}

/// Registrations whose row keys sort together and before the index keys.
fn registrations(rows: u64) -> Vec<u8> {
    let mut next = stream(11);
    let mut out = Vec::new();
    for i in 0..rows {
        out.extend_from_slice(&i.to_be_bytes());
        out.extend((0..1024).map(|_| cast::low_u8(next())));
        for index in 1..8u8 {
            out.push(index);
            out.extend_from_slice(&next().to_be_bytes()[1..]);
            out.extend_from_slice(&i.to_be_bytes());
        }
    }
    out
}

#[test]
fn registrations_are_durable_unique_and_scannable() {
    let input = registrations(320);
    for engine in ENGINES {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().to_str().unwrap();
        let load = [("REGISTER_WIDTH", "8"), ("REGISTER_DRAIN", "1")];
        let rows = numbers(
            "register_native",
            &[engine, path, "320", "load"],
            &load,
            &input,
        );
        assert_eq!(shape(&rows), [&[1][..], &[2; 40]].concat());
        let verify = [("REGISTER_RANGE", "1"), ("REGISTER_EXIT", "1")];
        let rows = numbers(
            "register_native",
            &[engine, path, "320", "verify"],
            &verify,
            &input,
        );
        assert_eq!(shape(&rows), [&[3; 1024][..], &[1]].concat());
        // A second load of the same rows must be refused as duplicates.
        assert!(
            !run(
                "register_native",
                &[engine, path, "320", "load"],
                &[],
                &input
            )
            .status
            .success()
        );
        let short = &input[..input.len() - 1];
        assert!(
            !run(
                "register_native",
                &[engine, path, "320", "verify"],
                &[],
                short
            )
            .status
            .success()
        );
    }
}

#[test]
fn patched_bytes_read_back() {
    const TOTAL: usize = 64 << 10;
    for (chunk, patch) in [(4096usize, 256usize), (4096, 4096), (1024, 4096)] {
        let mut next = stream(13);
        let mut expected: Vec<u8> = (0..TOTAL).map(|_| cast::low_u8(next())).collect();
        let mut input = expected.clone();
        for _ in 0..12 {
            let pos = (cast::to_usize(next()) % (TOTAL / patch)) * patch;
            let bytes: Vec<u8> = (0..patch).map(|_| cast::low_u8(next())).collect();
            input.extend_from_slice(&(pos as u64).to_le_bytes());
            input.extend_from_slice(&bytes);
            expected[pos..pos + patch].copy_from_slice(&bytes);
        }
        let sizes = [chunk.to_string(), TOTAL.to_string(), patch.to_string()];
        for engine in ENGINES {
            let dir = tempfile::tempdir().unwrap();
            let args = [
                engine,
                dir.path().to_str().unwrap(),
                &sizes[0],
                &sizes[1],
                &sizes[2],
            ];
            assert_eq!(
                shape(&numbers("blob_patch_native", &args, &[], &input)),
                [1; 12]
            );
            let stored = run("blob_patch_native", &args, &[], b"");
            assert!(stored.status.success());
            assert!(
                stored.stdout == expected,
                "{engine} chunk {chunk} patch {patch}"
            );
        }
    }
    let dir = tempfile::tempdir().unwrap();
    let args = [
        "lmdb",
        dir.path().to_str().unwrap(),
        "4096",
        "65536",
        "3000",
    ];
    assert_eq!(
        run("blob_patch_native", &args, &[], b"x").status.code(),
        Some(2)
    );
}

/// Writes 256 MiB per engine, so it runs only on request:
/// `cargo test --release --features native-engines -- --ignored`.
#[test]
#[ignore = "writes 256 MiB per engine"]
fn cold_reads_every_row_it_probes() {
    for engine in ["lmdb", "lmdb-random", "rocksdb"] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().to_str().unwrap();
        assert!(numbers("cold_native", &[engine, path, "load"], &[], b"").is_empty());
        assert_eq!(
            shape(&numbers("cold_native", &[engine, path, "read"], &[], b"")),
            [5, 5]
        );
        let batch = [
            ("PC_BATCH_SIZE", "16"),
            ("PC_SORT_KEYS", "1"),
            ("PC_PROBES", "512"),
        ];
        assert_eq!(
            shape(&numbers(
                "cold_native",
                &[engine, path, "read"],
                &batch,
                b""
            )),
            [5, 5]
        );
        let profile = [("PC_LIVE_ANON", "1")];
        let rows = numbers("cold_native", &[engine, path, "profile"], &profile, b"");
        assert_eq!(shape(&rows), [2, 5, 5, 1]);
    }
}
