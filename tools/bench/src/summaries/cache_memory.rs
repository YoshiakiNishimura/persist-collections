//! The `cache_memory` example: the heap a cache takes against the encoded
//! bytes its limit counts.
//!
//! Input rows: `key`, `value_bytes`, `rows`, `store_bytes`, `cache`
//! (`branches` or `leaves`), `pages`, `encoded_bytes`, and the live heap the
//! cache added as the bytes asked for (`asked_bytes`) and as the bytes the
//! allocator gave (`given_bytes`).
//!
//! One table per cache. `heap / encoded` is what a byte of the limit costs;
//! `heap per page` shows whether the cost follows the pages rather than
//! their bytes.
use super::{Entry, Outcome, integer};
use crate::table::Table;
use std::fmt::Write as _;

pub const ENTRY: Entry = Entry {
    name: "cache-memory",
    usage: "< cache_memory.csv",
    run: |input, _| summarize(input),
};

const CACHES: [(&str, &str); 2] = [
    ("branches", "Branch cache of a session, every branch held"),
    ("leaves", "Leaf memo, every leaf held"),
];

/// # Errors
///
/// When a field is not an integer, a cache is unknown, or a cache holds
/// nothing.
pub fn summarize(input: &str) -> Outcome {
    let table = Table::parse(input);
    let mut out = String::new();
    let mut seen = 0;
    for (cache, title) in CACHES {
        if !out.is_empty() {
            out.push('\n');
        }
        writeln!(
            out,
            "{title}\n\n| key | value bytes | rows | pages | encoded bytes | heap bytes | heap / encoded | asked / encoded | heap per page | encoded per page |\n| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"
        )
        .expect("write to a string");
        for row in table.rows().filter(|row| row.get("cache") == cache) {
            let field = |name| integer(row.get(name));
            let (pages, encoded) = (field("pages")?, field("encoded_bytes")?);
            let (asked, given) = (field("asked_bytes")?, field("given_bytes")?);
            if pages <= 0 || encoded <= 0 {
                return Err(format!("a {cache} cache that holds nothing"));
            }
            writeln!(
                out,
                "| {} | {} | {} | {pages} | {encoded} | {given} | {:.2} | {:.2} | {:.0} | {:.0} |",
                row.get("key"),
                field("value_bytes")?,
                field("rows")?,
                given as f64 / encoded as f64,
                asked as f64 / encoded as f64,
                given as f64 / pages as f64,
                encoded as f64 / pages as f64
            )
            .expect("write to a string");
            seen += 1;
        }
    }
    if seen != table.rows().len() {
        return Err("a row names a cache that is neither branches nor leaves".into());
    }
    if seen == 0 {
        return Err("the table has no rows".into());
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    const HEADER: &str =
        "key,value_bytes,rows,store_bytes,cache,pages,encoded_bytes,asked_bytes,given_bytes\n";

    #[test]
    fn ratios_per_cache() {
        let input = format!(
            "{HEADER}u64,8,4096,100000,branches,10,1000,2500,3000\nu64,8,4096,100000,leaves,4,8000,10000,12000\n"
        );
        let report = summarize(&input).unwrap();
        let lines: Vec<&str> = report.lines().collect();
        assert_eq!(lines[0], "Branch cache of a session, every branch held");
        assert_eq!(
            lines[4],
            "| u64 | 8 | 4096 | 10 | 1000 | 3000 | 3.00 | 2.50 | 300 | 100 |"
        );
        assert_eq!(lines[6], "Leaf memo, every leaf held");
        assert_eq!(
            lines[10],
            "| u64 | 8 | 4096 | 4 | 8000 | 12000 | 1.50 | 1.25 | 3000 | 2000 |"
        );
    }

    #[test]
    fn unknown_caches_and_empty_tables_are_rejected() {
        assert!(summarize(HEADER).is_err());
        assert!(summarize(&format!("{HEADER}u64,8,1,1,other,1,1,1,1\n")).is_err());
        assert!(summarize(&format!("{HEADER}u64,8,1,1,leaves,0,0,0,0\n")).is_err());
    }
}
