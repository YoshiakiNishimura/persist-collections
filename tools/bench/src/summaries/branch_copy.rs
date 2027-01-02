//! The `branch_copy` example: what it costs to hand a held branch to a
//! descent, by the way it is handed over.
//!
//! Input rows: `key`, `way`, `round`, and the `ns` that `hits` hand-overs
//! took. One line per key and way with the median over the rounds, the
//! spread, and the median as a difference to `borrow`, which copies nothing:
//! the difference is what the hand-over costs beyond finding the child.
use super::{Entry, Outcome, integer};
use crate::{stats::median, table::Table};
use std::{collections::BTreeMap, fmt::Write as _};

pub const ENTRY: Entry = Entry {
    name: "branch-copy",
    usage: "< branch_copy.csv",
    run: |input, _| summarize(input),
};

const REFERENCE: &str = "borrow";

/// # Errors
///
/// When a field is not an integer, a row has no hits, the table is empty,
/// or a key lacks the `borrow` way.
pub fn summarize(input: &str) -> Outcome {
    let table = Table::parse(input);
    // Keys and ways in the order of their first rows.
    let mut order: Vec<(String, String)> = Vec::new();
    let mut found: BTreeMap<(String, String), Vec<f64>> = BTreeMap::new();
    for row in table.rows() {
        let (ns, hits) = (integer(row.get("ns"))?, integer(row.get("hits"))?);
        if hits <= 0 {
            return Err("a row without hits".into());
        }
        let name = (row.get("key").to_owned(), row.get("way").to_owned());
        if !order.contains(&name) {
            order.push(name.clone());
        }
        found.entry(name).or_default().push(ns as f64 / hits as f64);
    }
    if order.is_empty() {
        return Err("the table has no rows".into());
    }
    let mut out = String::from(
        "| key | way | ns per hit | least | most | beyond borrow |\n| --- | --- | ---: | ---: | ---: | ---: |\n",
    );
    for (key, way) in order {
        let times = &found[&(key.clone(), way.clone())];
        let base = found
            .get(&(key.clone(), REFERENCE.to_owned()))
            .ok_or_else(|| format!("{key}: no way named {REFERENCE}"))?;
        let middle = median(times.iter().copied());
        writeln!(
            out,
            "| {key} | {way} | {middle:.1} | {:.1} | {:.1} | {:+.1} |",
            times.iter().copied().fold(f64::INFINITY, f64::min),
            times.iter().copied().fold(0.0, f64::max),
            middle - median(base.iter().copied())
        )
        .expect("write to a string");
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn medians_and_the_difference_to_borrowing() {
        let input = "key,way,round,ns,hits\nu64,copy-all,0,800,10\nu64,borrow,0,300,10\nu64,copy-all,1,1000,10\nu64,borrow,1,500,10\n";
        let report = summarize(input).unwrap();
        let lines: Vec<&str> = report.lines().collect();
        assert_eq!(lines[2], "| u64 | copy-all | 90.0 | 80.0 | 100.0 | +50.0 |");
        assert_eq!(lines[3], "| u64 | borrow | 40.0 | 30.0 | 50.0 | +0.0 |");
    }

    #[test]
    fn incomplete_tables_are_rejected() {
        assert!(summarize("key,way,round,ns,hits\n").is_err());
        assert!(summarize("key,way,round,ns,hits\nu64,copy-all,0,800,10\n").is_err());
        assert!(summarize("key,way,round,ns,hits\nu64,borrow,0,800,0\n").is_err());
    }
}
