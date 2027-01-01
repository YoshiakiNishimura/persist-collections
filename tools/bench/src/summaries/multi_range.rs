//! The `multi_range` example: the median time of a batch of ranges under
//! each reading strategy, by layout, range length and degree of overlap.
//!
//! Input rows, with a header: round, layout, keys per range, degree, ranges
//! in the batch, rows the batch delivers, distinct keys among them, strategy
//! and nanoseconds. Every case must hold the same rounds for every strategy.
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
const NS_PER_MS: f64 = 1e6;

/// Layout, keys per range and degree.
type Case = (String, i64, i64);

/// What the rows of one case say: the rows and distinct keys of its batches
/// and, for each strategy, the milliseconds of every round.
struct Measured {
    sizes: (i64, i64),
    times: [BTreeMap<i64, f64>; 3],
}

/// The Markdown table of a run.
///
/// # Errors
///
/// When a field is not an integer, a strategy is unknown, the rows of a case
/// disagree about the size of its batches, or a case does not hold the same
/// rounds for every strategy.
pub fn summarize(input: &str) -> Outcome {
    let table = Table::parse(input);
    let mut cases: BTreeMap<Case, Measured> = BTreeMap::new();
    for row in table.rows() {
        let field = |name| integer(row.get(name));
        let case = (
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
            .insert(field("round")?, field("ns")? as f64 / NS_PER_MS)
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
    let mut out = String::from(
        "| layout | keys per range | degree | rows | distinct keys | rows per key | each ms | ascending ms | coalesced ms | ascending / each | coalesced / each |\n\
         | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |\n",
    );
    for ((layout, len, degree), measured) in &cases {
        let ((rows, distinct), times) = (measured.sizes, &measured.times);
        let rounds: Vec<&i64> = times[0].keys().collect();
        if times.iter().any(|t| !t.keys().eq(rounds.iter().copied())) {
            return Err(format!(
                "{layout} / {len} / {degree}: the strategies do not hold the same rounds"
            ));
        }
        let [each, ascending, coalesced] =
            [0, 1, 2].map(|strategy| median(times[strategy].values().copied()));
        if each == 0.0 || distinct == 0 {
            return Err(format!("{layout} / {len} / {degree}: a zero measurement"));
        }
        writeln!(
            out,
            "| {layout} | {len} | {degree} | {rows} | {distinct} | {:.2} | {each:.3} | {ascending:.3} | {coalesced:.3} | {:.2} | {:.2} |",
            rows as f64 / distinct as f64,
            ascending / each,
            coalesced / each
        )
        .expect("write to a string");
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    const HEADER: &str = "round,layout,len,degree,ranges,rows,distinct,strategy,ns\n";

    fn run(rows: &[&str]) -> String {
        format!("{HEADER}{}\n", rows.join("\n"))
    }

    #[test]
    fn medians_and_ratios_of_one_case() {
        let input = run(&[
            "0,dense,16,4,8,128,44,each,4000000",
            "0,dense,16,4,8,128,44,ascending,2000000",
            "0,dense,16,4,8,128,44,coalesced,1000000",
            "1,dense,16,4,8,128,44,coalesced,3000000",
            "1,dense,16,4,8,128,44,each,8000000",
            "1,dense,16,4,8,128,44,ascending,4000000",
            "2,dense,16,4,8,128,44,each,6000000",
            "2,dense,16,4,8,128,44,ascending,9000000",
            "2,dense,16,4,8,128,44,coalesced,2000000",
        ]);
        let report = summarize(&input).unwrap();
        assert_eq!(
            report.lines().nth(2),
            Some("| dense | 16 | 4 | 128 | 44 | 2.91 | 6.000 | 4.000 | 2.000 | 0.67 | 0.33 |")
        );
        assert_eq!(report.lines().count(), 3);
    }

    #[test]
    fn incomplete_and_inconsistent_runs_are_rejected() {
        assert!(summarize(HEADER).is_err());
        let missing = run(&[
            "0,dense,16,4,8,128,44,each,4",
            "0,dense,16,4,8,128,44,ascending,2",
        ]);
        assert!(summarize(&missing).unwrap_err().contains("same rounds"));
        let repeated = run(&[
            "0,dense,16,4,8,128,44,each,4",
            "0,dense,16,4,8,128,44,each,5",
        ]);
        assert!(summarize(&repeated).unwrap_err().contains("repeats"));
        let resized = run(&[
            "0,dense,16,4,8,128,44,each,4",
            "0,dense,16,4,8,128,45,ascending,5",
        ]);
        assert!(summarize(&resized).unwrap_err().contains("batches"));
        let unknown = run(&["0,dense,16,4,8,128,44,sideways,4"]);
        assert!(
            summarize(&unknown)
                .unwrap_err()
                .contains("unknown strategy")
        );
    }
}
