//! The `multi_range` example: the median time of a batch of ranges under
//! each reading strategy, and the pages it brought into the page cache, by
//! value size, session, cache state, layout, range length and degree of
//! overlap.
//!
//! Input rows, with a header: value size and store size in bytes, session
//! and the byte limit of its cache, cache state, round, layout, keys per
//! range, degree, ranges in the batch, rows the batch delivers, distinct
//! keys among them, strategy, nanoseconds, pages read, and the pages and
//! bytes the session's cache held afterwards. A part of the input may hold
//! some of the strategies only; every case of it must hold the same rounds
//! for each of them. The report has a part per value size and session, in
//! the order of the input; a part has, per cache state, a table of times
//! and, when any trial read a page, a table of pages. The ratios are to the
//! first strategy of the part.
use super::{Entry, Outcome, integer};
use crate::{stats::median, table::Table};
use std::{collections::BTreeMap, fmt::Write as _};

pub const ENTRY: Entry = Entry {
    name: "multi-range",
    usage: "< multi_range.csv",
    run: |input, _| summarize(input),
};

/// The strategies in report order: three built from single-range scans,
/// the four schedules of the library, and the same four through its cached
/// call.
const STRATEGIES: [&str; 11] = [
    "each",
    "ascending",
    "coalesced",
    "api-given",
    "api-ascending",
    "api-auto",
    "api-auto-bridge",
    "cached-given",
    "cached-ascending",
    "cached-auto",
    "cached-auto-bridge",
];
/// The cache states in report order: the one without I/O first.
const STATES: [&str; 2] = ["warm", "cold"];
const NS_PER_MS: f64 = 1e6;

/// Cache state, layout, keys per range and degree.
type Case = (String, String, i64, i64);

/// The trials of one value size in one session.
struct Part {
    value_bytes: i64,
    session: String,
    store_bytes: i64,
    limit: i64,
    /// The most bytes the session's cache held after a trial.
    held: i64,
    /// Whether any row of the part names the strategy.
    present: [bool; STRATEGIES.len()],
    cases: BTreeMap<Case, Measured>,
}

const KIB: f64 = 1024.0;

/// A byte count in the largest unit that leaves a whole part.
fn size(bytes: i64) -> String {
    let bytes = bytes as f64;
    if bytes >= KIB * KIB {
        format!("{:.0} MiB", bytes / KIB / KIB)
    } else if bytes >= KIB {
        format!("{:.0} KiB", bytes / KIB)
    } else {
        format!("{bytes:.0} B")
    }
}

/// What the rows of one case say: the rows and distinct keys of its batches
/// and, for each strategy, the milliseconds and the pages read of every round.
struct Measured {
    sizes: (i64, i64),
    rounds: [BTreeMap<i64, (f64, f64)>; STRATEGIES.len()],
}

/// The medians of one case: milliseconds and pages of each strategy of the
/// part.
struct Medians {
    label: String,
    millis: Vec<f64>,
    pages: Vec<f64>,
}

fn heading(out: &mut String, title: &str, columns: &[usize]) {
    let names: Vec<&str> = columns.iter().map(|&at| STRATEGIES[at]).collect();
    writeln!(
        out,
        "\n{title}\n\n| layout | keys per range | degree | rows per key | {} |\n| --- | ---: | ---: | ---: |{}",
        names.join(" | "),
        " ---: |".repeat(names.len())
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
    let mut parts: Vec<Part> = Vec::new();
    for row in table.rows() {
        let field = |name| integer(row.get(name));
        let (value_bytes, session) = (field("value_bytes")?, row.get("session"));
        let at = parts
            .iter()
            .position(|part| part.value_bytes == value_bytes && part.session == session);
        let at = if let Some(at) = at {
            at
        } else {
            parts.push(Part {
                value_bytes,
                session: session.to_owned(),
                store_bytes: field("store_bytes")?,
                limit: field("cache_limit")?,
                held: 0,
                present: [false; STRATEGIES.len()],
                cases: BTreeMap::new(),
            });
            parts.len() - 1
        };
        let part = &mut parts[at];
        part.held = part.held.max(field("cached_bytes")?);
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
        part.present[strategy] = true;
        let measured = part.cases.entry(case.clone()).or_insert_with(|| Measured {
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
    if parts.is_empty() {
        return Err("the table has no rows".into());
    }
    let mut out = String::new();
    for part in &parts {
        if !out.is_empty() {
            out.push('\n');
        }
        write!(
            out,
            "Values of {} in a store of {}, session {}",
            size(part.value_bytes),
            size(part.store_bytes),
            part.session
        )
        .expect("write to a string");
        if part.limit > 0 || part.held > 0 {
            write!(
                out,
                " (cache limit {}, at most {} held)",
                size(part.limit),
                size(part.held)
            )
            .expect("write to a string");
        }
        out.push('\n');
        let columns: Vec<usize> = (0..STRATEGIES.len())
            .filter(|&at| part.present[at])
            .collect();
        tables(&mut out, &part.cases, &columns)?;
    }
    Ok(out)
}

/// The tables of one part, warm before cold, with a column for each of its
/// strategies.
fn tables(
    out: &mut String,
    cases: &BTreeMap<Case, Measured>,
    columns: &[usize],
) -> Result<(), String> {
    let first = STRATEGIES[columns[0]];
    if let Some(other) = cases.keys().find(|case| !STATES.contains(&case.0.as_str())) {
        return Err(format!("unknown cache state {:?}", other.0));
    }
    for state in STATES {
        let mut rows = Vec::new();
        for ((_, layout, len, degree), measured) in cases.iter().filter(|(case, _)| case.0 == state)
        {
            let name = format!("{state} / {layout} / {len} / {degree}");
            let reference: Vec<&i64> = measured.rounds[columns[0]].keys().collect();
            if columns
                .iter()
                .any(|&at| !measured.rounds[at].keys().eq(reference.iter().copied()))
            {
                return Err(format!(
                    "{name}: the strategies do not hold the same rounds"
                ));
            }
            let (delivered, distinct) = measured.sizes;
            let millis: Vec<f64> = columns
                .iter()
                .map(|&at| median(measured.rounds[at].values().map(|found| found.0)))
                .collect();
            if millis[0] == 0.0 || distinct == 0 {
                return Err(format!("{name}: a zero measurement"));
            }
            rows.push(Medians {
                label: format!(
                    "| {layout} | {len} | {degree} | {:.2} |",
                    delivered as f64 / distinct as f64
                ),
                millis,
                pages: columns
                    .iter()
                    .map(|&at| median(measured.rounds[at].values().map(|found| found.1)))
                    .collect(),
            });
        }
        if rows.is_empty() {
            continue;
        }
        heading(
            out,
            &format!("Page cache {state}: milliseconds, and the ratio to {first}"),
            columns,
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
            heading(out, &format!("Page cache {state}: pages read"), columns);
            for row in &rows {
                out.push_str(&row.label);
                for pages in &row.pages {
                    write!(out, " {pages:.0} |").expect("write to a string");
                }
                out.push('\n');
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const HEADER: &str = "value_bytes,store_bytes,session,cache_limit,cache,round,layout,len,degree,ranges,rows,distinct,strategy,ns,pages_read,cached_pages,cached_bytes\n";

    /// One round of one case: a time and a page count for every strategy.
    fn round(cache: &str, round: u32, found: [(u32, u32); 7]) -> String {
        STRATEGIES
            .iter()
            .zip(found)
            .fold(String::new(), |mut text, (strategy, (ms, pages))| {
                writeln!(
                    text,
                    "8,3145728,none,0,{cache},{round},dense,16,4,8,128,44,{strategy},{ms}000000,{pages},0,0"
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
            lines[2],
            "Page cache warm: milliseconds, and the ratio to each"
        );
        assert_eq!(
            lines[4],
            "| layout | keys per range | degree | rows per key | each | ascending | coalesced | api-given | api-ascending | api-auto | api-auto-bridge |"
        );
        assert_eq!(
            lines[6],
            "| dense | 16 | 4 | 2.91 | 6.000 | 4.000 (0.67) | 2.000 (0.33) | 6.000 (1.00) | 4.000 (0.67) | 2.000 (0.33) | 2.000 (0.33) |"
        );
        // A warm run reads no page, so it has no table of pages.
        assert_eq!(
            lines[8],
            "Page cache cold: milliseconds, and the ratio to each"
        );
        assert_eq!(
            lines[12],
            "| dense | 16 | 4 | 2.91 | 9.000 | 3.000 (0.33) | 4.000 (0.44) | 9.000 (1.00) | 3.000 (0.33) | 4.000 (0.44) | 3.000 (0.33) |"
        );
        assert_eq!(lines[14], "Page cache cold: pages read");
        assert_eq!(
            lines[18],
            "| dense | 16 | 4 | 2.91 | 30 | 20 | 10 | 30 | 20 | 10 | 8 |"
        );
        assert_eq!(lines.len(), 19);
        assert_eq!(lines[0], "Values of 8 B in a store of 3 MiB, session none");
        // A second session follows as its own part, with what its cache held.
        let cached = round("warm", 0, quiet([4; 7]))
            .replace(",none,0,", ",branches,65536,")
            .replace(",0,0\n", ",3,2048\n");
        let both = summarize(&format!("{input}{cached}")).unwrap();
        assert!(both.starts_with(&report));
        assert_eq!(
            both.lines().nth(20),
            Some(
                "Values of 8 B in a store of 3 MiB, session branches (cache limit 64 KiB, at most 2 KiB held)"
            )
        );
    }

    #[test]
    fn incomplete_and_inconsistent_runs_are_rejected() {
        assert!(summarize(HEADER).is_err());
        let full = round("warm", 0, [(4, 0); 7]);
        // A strategy that a part never names is left out of its tables.
        let fewer = full
            .lines()
            .take(6)
            .fold(HEADER.to_owned(), |text, line| text + line + "\n");
        assert!(!summarize(&fewer).unwrap().contains("api-auto-bridge"));
        // One that it names must be there in every round.
        let missing = format!("{fewer}{}", round("warm", 1, [(4, 0); 7]));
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
