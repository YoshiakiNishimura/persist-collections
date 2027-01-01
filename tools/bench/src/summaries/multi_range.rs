//! The `multi_range` example: the median time of a batch of ranges under
//! each reading strategy, and the pages it brought into the page cache, by
//! cache state, layout, range length and degree of overlap.
//!
//! Input rows, with a header: cache state, round, layout, keys per range,
//! degree, ranges in the batch, rows the batch delivers, distinct keys among
//! them, strategy, nanoseconds and pages read. Every case must hold the same
//! rounds for every strategy. The report has one table per cache state.
use super::{Entry, Outcome, integer};
use crate::{stats::median, table::Table};
use std::{collections::BTreeMap, fmt::Write as _};

pub const ENTRY: Entry = Entry {
    name: "multi-range",
    usage: "< multi_range.csv",
    run: |input, _| summarize(input),
};

/// The strategies in report order. The first is the reference of the ratios.
const STRATEGIES: [&str; 3] = ["each", "ascending", "coalesced"];
/// The cache states in report order: the one without I/O first.
const STATES: [&str; 2] = ["warm", "cold"];
const NS_PER_MS: f64 = 1e6;
const HEADING: &str = "| layout | keys per range | degree | rows per key | each ms | ascending ms | coalesced ms | ascending / each | coalesced / each | each pages | ascending pages | coalesced pages |\n\
                       | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |";

/// Cache state, layout, keys per range and degree.
type Case = (String, String, i64, i64);

/// What the rows of one case say: the rows and distinct keys of its batches
/// and, for each strategy, the milliseconds and the pages read of every round.
struct Measured {
    sizes: (i64, i64),
    times: [BTreeMap<i64, (f64, f64)>; 3],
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
            times: Default::default(),
        });
        if measured.sizes != sizes {
            return Err(format!(
                "{case:?}: batches of {:?} and of {sizes:?} rows",
                measured.sizes
            ));
        }
        if measured.times[strategy]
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
    for ((cache, layout, len, degree), measured) in STATES
        .iter()
        .flat_map(|state| cases.iter().filter(move |(case, _)| case.0 == *state))
    {
        if !out.contains(&format!("Page cache: {cache}\n")) {
            if !out.is_empty() {
                out.push('\n');
            }
            writeln!(out, "Page cache: {cache}\n\n{HEADING}").expect("write to a string");
        }
        let ((rows, distinct), times) = (measured.sizes, &measured.times);
        let rounds: Vec<&i64> = times[0].keys().collect();
        if times.iter().any(|t| !t.keys().eq(rounds.iter().copied())) {
            return Err(format!(
                "{cache} / {layout} / {len} / {degree}: the strategies do not hold the same rounds"
            ));
        }
        let [each, ascending, coalesced] =
            [0, 1, 2].map(|strategy| median(times[strategy].values().map(|found| found.0)));
        let pages = [0, 1, 2].map(|strategy| median(times[strategy].values().map(|found| found.1)));
        if each == 0.0 || distinct == 0 {
            return Err(format!(
                "{cache} / {layout} / {len} / {degree}: a zero measurement"
            ));
        }
        writeln!(
            out,
            "| {layout} | {len} | {degree} | {:.2} | {each:.3} | {ascending:.3} | {coalesced:.3} | {:.2} | {:.2} | {:.0} | {:.0} | {:.0} |",
            rows as f64 / distinct as f64,
            ascending / each,
            coalesced / each,
            pages[0],
            pages[1],
            pages[2]
        )
        .expect("write to a string");
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    const HEADER: &str =
        "cache,round,layout,len,degree,ranges,rows,distinct,strategy,ns,pages_read\n";

    fn run(rows: &[&str]) -> String {
        format!("{HEADER}{}\n", rows.join("\n"))
    }

    #[test]
    fn medians_ratios_and_pages_of_each_cache_state() {
        let input = run(&[
            "warm,0,dense,16,4,8,128,44,each,4000000,0",
            "warm,0,dense,16,4,8,128,44,ascending,2000000,0",
            "warm,0,dense,16,4,8,128,44,coalesced,1000000,0",
            "warm,1,dense,16,4,8,128,44,coalesced,3000000,0",
            "warm,1,dense,16,4,8,128,44,each,8000000,0",
            "warm,1,dense,16,4,8,128,44,ascending,4000000,0",
            "warm,2,dense,16,4,8,128,44,each,6000000,0",
            "warm,2,dense,16,4,8,128,44,ascending,9000000,0",
            "warm,2,dense,16,4,8,128,44,coalesced,2000000,0",
            "cold,0,dense,16,4,8,128,44,each,9000000,30",
            "cold,0,dense,16,4,8,128,44,ascending,3000000,20",
            "cold,0,dense,16,4,8,128,44,coalesced,4500000,10",
        ]);
        let report = summarize(&input).unwrap();
        let lines: Vec<&str> = report.lines().collect();
        assert_eq!(lines[0], "Page cache: warm");
        assert_eq!(
            lines[4],
            "| dense | 16 | 4 | 2.91 | 6.000 | 4.000 | 2.000 | 0.67 | 0.33 | 0 | 0 | 0 |"
        );
        assert_eq!(lines[6], "Page cache: cold");
        assert_eq!(
            lines[10],
            "| dense | 16 | 4 | 2.91 | 9.000 | 3.000 | 4.500 | 0.33 | 0.50 | 30 | 20 | 10 |"
        );
        assert_eq!(lines.len(), 11);
    }

    #[test]
    fn incomplete_and_inconsistent_runs_are_rejected() {
        assert!(summarize(HEADER).is_err());
        let missing = run(&[
            "warm,0,dense,16,4,8,128,44,each,4,0",
            "warm,0,dense,16,4,8,128,44,ascending,2,0",
        ]);
        assert!(summarize(&missing).unwrap_err().contains("same rounds"));
        let repeated = run(&[
            "warm,0,dense,16,4,8,128,44,each,4,0",
            "warm,0,dense,16,4,8,128,44,each,5,0",
        ]);
        assert!(summarize(&repeated).unwrap_err().contains("repeats"));
        let resized = run(&[
            "warm,0,dense,16,4,8,128,44,each,4,0",
            "warm,0,dense,16,4,8,128,45,ascending,5,0",
        ]);
        assert!(summarize(&resized).unwrap_err().contains("batches"));
        let unknown = run(&["warm,0,dense,16,4,8,128,44,sideways,4,0"]);
        assert!(
            summarize(&unknown)
                .unwrap_err()
                .contains("unknown strategy")
        );
        let tepid = run(&[
            "tepid,0,dense,16,4,8,128,44,each,4,0",
            "tepid,0,dense,16,4,8,128,44,ascending,4,0",
            "tepid,0,dense,16,4,8,128,44,coalesced,4,0",
        ]);
        assert!(
            summarize(&tepid)
                .unwrap_err()
                .contains("unknown cache state")
        );
    }
}
