//! The timer wrapper: its line protocol and what it charges to each span.
use std::{fs, process::Command};

fn timed(arguments: &[&str]) -> (bool, Vec<String>) {
    let output = Command::new(env!("CARGO_BIN_EXE_timed_probe"))
        .args(arguments)
        .output()
        .unwrap();
    let lines = String::from_utf8(output.stdout)
        .unwrap()
        .lines()
        .map(str::to_owned)
        .collect();
    (output.status.success(), lines)
}

fn numbers(line: &str) -> Vec<u128> {
    line.split(',').map(|n| n.parse().unwrap()).collect()
}

#[cfg(unix)]
#[test]
fn reports_preloaded_bytes_and_consistent_spans() {
    let dir = tempfile::tempdir().unwrap();
    fs::create_dir(dir.path().join("nested")).unwrap();
    fs::write(dir.path().join("a"), vec![1u8; 5000]).unwrap();
    fs::write(dir.path().join("nested/b"), vec![2u8; 123]).unwrap();
    let (ok, lines) = timed(&[
        dir.path().to_str().unwrap(),
        "sh",
        "-c",
        "sleep 0.05; echo probe",
    ]);
    assert!(ok);
    assert_eq!(lines[0], "probe");
    let report = numbers(&lines[1]);
    assert_eq!(report[0], 5123);
    assert_eq!(report[1] + report[2], report[3]);
    // The probe span holds the sleep; the preload span does not.
    assert!(report[2] >= 50_000_000 && report[1] > 0);

    let (ok, lines) = timed(&["-", "echo", "cold"]);
    assert!(ok);
    assert_eq!(lines[0], "cold");
    assert_eq!(numbers(&lines[1])[0], 0);

    let (ok, lines) = timed(&["-", "sh", "-c", "exit 3"]);
    assert!(!ok && lines.is_empty());
}
