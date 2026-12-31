//! The ignored latency tests of the library (`tests/history_latency.rs` at
//! the repository root) as measured programs. Each prints tagged
//! comma-separated lines among the test harness's own output; the drivers
//! select a variant through `GC_*` variables and keep the tagged lines.
use crate::process::Trial;

/// The harness prefixes the first line a test prints with its own progress
/// text, so a tag is searched for inside a line, not only at its start.
pub fn tagged<'a>(log: &'a str, tag: &'a str) -> impl Iterator<Item = &'a str> {
    log.lines()
        .filter_map(move |line| line.split_once(tag).map(|(_, rest)| rest))
}

/// Run exactly one ignored test of a prebuilt test binary and let it print.
pub fn test(binary: &str, name: &str) -> Trial {
    Trial::new(binary).args(["--ignored", "--exact", name, "--nocapture"])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finds_tags_behind_harness_text() {
        let log = "running 1 test\ntest t ... period,1,2\nperiod,3,4\nother\n";
        assert_eq!(tagged(log, "period,").collect::<Vec<_>>(), ["1,2", "3,4"]);
    }
}
