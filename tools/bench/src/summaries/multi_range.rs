//! The `multi_range` example: the median time of a batch of ranges under
//! each reading strategy, and the pages it brought into the page cache, by
//! cache state, layout, range length and degree of overlap.
//!
//! Input rows, with a header: cache state, round, layout, keys per range,
//! degree, ranges in the batch, rows the batch delivers, distinct keys among
//! them, strategy, nanoseconds and pages read. Every case must hold the same
//! rounds for every strategy. The report has, per cache state, a table of
//! times and, when any trial read a page, a table of pages.
use super::{Entry, Outcome, integer};
use crate::{stats::median, table::Table};
use std::{collections::BTreeMap, fmt::Write as _};

pub const ENTRY: Entry = Entry {
    name: "multi-range",
    usage: "< multi_range.csv",
    run: |input, _| summarize(input),
};

/// The strategies in report order: three built from single-range scans,
/// then the four schedules of the library. The first is the reference of
/// the ratios.
const STRATEGIES: [&str; 7] = [
    "each",
    "ascending",
    "coalesced",
    "api-given",
    "api-ascending",
    "api-auto",
    "api-auto-bridge",
];
/// The cache states in report order: the one without I/O first.
const STATES: [&str; 2] = ["warm", "cold"];
const NS_PER_MS: f64 = 1e6;

/// Cache state, layout, keys per range and degree.
type Case = (String, String, i64, i64);

/// What the rows of one case say: the rows and distinct keys of its batches
/// and, for each strategy, the milliseconds and the pages read of every round.
struct Measured {
    sizes: (i64, i64),
    rounds: [BTreeMap<i64, (f64, f64)>; STRATEGIES.len()],
}

/// The medians of one case: milliseconds and pages of each strategy.
struct Medians {
    label: String,
    millis: [f64; STRATEGIES.len()],
    pages: [f64; STRATEGIES.len()],
}

fn heading(out: &mut String, title: &str) {
    if !out.is_empty() {
        out.push('\n');
    }
    writeln!(
        out,
        "{title}\n\n| layout | keys per range | degree | rows per key | {} |\n| --- | ---: | ---: | ---: |{}",
        STRATEGIES.join(" | "),
        " ---: |".repeat(STRATEGIES.len())
    )
    .expect("write to a string");
}

/// The Markdown tables of a run, warm before cold.
///
/// # Errors
///
/// When a field is not an integer, a strategy or a cache state is unknown,
/// the rows of a case disagree about the size of its batches, or a case does
/// not hold the same rounds for every strategy.
pub fn summarize(input: &str) -> Outcome {
    let table = Table::parse(input);
    let mut cases: BTreeMap<Case, Measured> = BTreeMap::new();
    for row in table.rows() {
        let field = |name| integer(row.get(name));
        let case = (
            row.get("cache").to_owned(),
            row.get("layout").to_owned(),
            field("len")?,
            field("degree")?,
        );
        let sizes = (field("rows")?, field("distinct")?);
        let strategy = STRATEGIES
            .iter()
            .position(|name| *name == row.get("strategy"))
            .ok_or_else(|| format!("unknown strategy {:?}", row.get("strategy")))?;
        let measured = cases.entry(case.clone()).or_insert_with(|| Measured {
            sizes,
            rounds: Default::default(),
        });
        if measured.sizes != sizes {
            return Err(format!(
                "{case:?}: batches of {:?} and of {sizes:?} rows",
                measured.sizes
            ));
        }
        if measured.rounds[strategy]
            .insert(
                field("round")?,
                (field("ns")? as f64 / NS_PER_MS, field("pages_read")? as f64),
            )
            .is_some()
        {
            return Err(format!(
                "{case:?}: a round repeats for {}",
                STRATEGIES[strategy]
            ));
        }
    }
    if cases.is_empty() {
        return Err("the table has no rows".into());
    }
    if let Some(other) = cases.keys().find(|case| !STATES.contains(&case.0.as_str())) {
        return Err(format!("unknown cache state {:?}", other.0));
    }
    let mut out = String::new();
    for state in STATES {
        let mut rows = Vec::new();
        for ((_, layout, len, degree), measured) in cases.iter().filter(|(case, _)| case.0 == state)
        {
            let name = format!("{state} / {layout} / {len} / {degree}");
            let reference: Vec<&i64> = measured.rounds[0].keys().collect();
            if measured
                .rounds
                .iter()
                .any(|rounds| !rounds.keys().eq(reference.iter().copied()))
            {
                return Err(format!(
                    "{name}: the strategies do not hold the same rounds"
                ));
            }
            let (delivered, distinct) = measured.sizes;
            let millis = [0, 1, 2, 3, 4, 5, 6]
                .map(|s: usize| median(measured.rounds[s].values().map(|found| found.0)));
            if millis[0] == 0.0 || distinct == 0 {
                return Err(format!("{name}: a zero measurement"));
            }
            rows.push(Medians {
                label: format!(
                    "| {layout} | {len} | {degree} | {:.2} |",
                    delivered as f64 / distinct as f64
                ),
                millis,
                pages: [0, 1, 2, 3, 4, 5, 6]
                    .map(|s: usize| median(measured.rounds[s].values().map(|found| found.1))),
            });
        }
        if rows.is_empty() {
            continue;
        }
        heading(
            &mut out,
            &format!("Page cache {state}: milliseconds, and the ratio to each"),
        );
        for row in &rows {
            out.push_str(&row.label);
            write!(out, " {:.3} |", row.millis[0]).expect("write to a string");
            for millis in &row.millis[1..] {
                write!(out, " {millis:.3} ({:.2}) |", millis / row.millis[0])
                    .expect("write to a string");
            }
            out.push('\n');
        }
        if rows.iter().any(|row| row.pages.iter().any(|&p| p > 0.0)) {
            heading(&mut out, &format!("Page cache {state}: pages read"));
            for row in &rows {
                out.push_str(&row.label);
                for pages in &row.pages {
                    write!(out, " {pages:.0} |").expect("write to a string");
                }
                out.push('\n');
            }
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    const HEADER: &str =
        "cache,round,layout,len,degree,ranges,rows,distinct,strategy,ns,pages_read\n";

    /// One round of one case: a time and a page count for every strategy.
    fn round(cache: &str, round: u32, found: [(u32, u32); 7]) -> String {
        STRATEGIES
            .iter()
            .zip(found)
            .fold(String::new(), |mut text, (strategy, (ms, pages))| {
                writeln!(
                    text,
                    "{cache},{round},dense,16,4,8,128,44,{strategy},{ms}000000,{pages}"
                )
                .expect("write to a string");
                text
            })
    }

    #[test]
    fn medians_ratios_and_pages_of_each_cache_state() {
        let quiet = |ms: [u32; 7]| ms.map(|ms| (ms, 0));
        let input = [
            HEADER.to_owned(),
            round("warm", 0, quiet([4, 2, 1, 4, 2, 1, 1])),
            round("warm", 1, quiet([8, 4, 3, 8, 4, 3, 2])),
            round("warm", 2, quiet([6, 9, 2, 6, 9, 2, 3])),
            round(
                "cold",
                0,
                [(9, 30), (3, 20), (4, 10), (9, 30), (3, 20), (4, 10), (3, 8)],
            ),
        ]
        .concat();
        let report = summarize(&input).unwrap();
        let lines: Vec<&str> = report.lines().collect();
        assert_eq!(
            lines[0],
            "Page cache warm: milliseconds, and the ratio to each"
        );
        assert_eq!(
            lines[2],
            "| layout | keys per range | degree | rows per key | each | ascending | coalesced | api-given | api-ascending | api-auto | api-auto-bridge |"
        );
        assert_eq!(
            lines[4],
            "| dense | 16 | 4 | 2.91 | 6.000 | 4.000 (0.67) | 2.000 (0.33) | 6.000 (1.00) | 4.000 (0.67) | 2.000 (0.33) | 2.000 (0.33) |"
        );
        // A warm run reads no page, so it has no table of pages.
        assert_eq!(
            lines[6],
            "Page cache cold: milliseconds, and the ratio to each"
        );
        assert_eq!(
            lines[10],
            "| dense | 16 | 4 | 2.91 | 9.000 | 3.000 (0.33) | 4.000 (0.44) | 9.000 (1.00) | 3.000 (0.33) | 4.000 (0.44) | 3.000 (0.33) |"
        );
        assert_eq!(lines[12], "Page cache cold: pages read");
        assert_eq!(
            lines[16],
            "| dense | 16 | 4 | 2.91 | 30 | 20 | 10 | 30 | 20 | 10 | 8 |"
        );
        assert_eq!(lines.len(), 17);
    }

    #[test]
    fn incomplete_and_inconsistent_runs_are_rejected() {
        assert!(summarize(HEADER).is_err());
        let full = round("warm", 0, [(4, 0); 7]);
        let missing = full
            .lines()
            .take(6)
            .fold(HEADER.to_owned(), |text, line| text + line + "\n");
        assert!(summarize(&missing).unwrap_err().contains("same rounds"));
        let repeated = format!("{HEADER}{full}{full}");
        assert!(summarize(&repeated).unwrap_err().contains("repeats"));
        let resized =
            format!("{HEADER}{full}").replacen(",128,44,ascending", ",128,45,ascending", 1);
        assert!(summarize(&resized).unwrap_err().contains("batches"));
        let unknown = format!("{HEADER}{full}").replacen("coalesced", "sideways", 1);
        assert!(
            summarize(&unknown)
                .unwrap_err()
                .contains("unknown strategy")
        );
        let tepid = format!("{HEADER}{}", round("tepid", 0, [(4, 0); 7]));
        assert!(
            summarize(&tepid)
                .unwrap_err()
                .contains("unknown cache state")
        );
    }
}
