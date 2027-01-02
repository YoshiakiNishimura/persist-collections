//! Summaries of measured rows as Markdown.
//!
//! A summary is a function from the CSV text a measured program prints, and
//! a few arguments, to the text of a report. It reads no file and no clock,
//! so it can be checked on literal input. `lab summary <name>` feeds it the
//! standard input.

#![expect(
    clippy::cast_precision_loss,
    reason = "summaries turn measured integers into rates and averages for display"
)]
use crate::cast;
use crate::{stats::sorted, table};

pub mod branch_copy;
pub mod cache_memory;
pub mod contracts;
pub mod mixed_contracts;
pub mod multi_range;
pub mod multi_range_adapt;
pub mod multi_range_kept;
pub mod multi_range_memo;
pub mod multi_range_pool;
pub mod multi_range_shift;
pub mod size_reads;

pub type Outcome = Result<String, String>;

/// One summary and how to call it.
pub struct Entry {
    pub name: &'static str,
    /// The arguments after the name, for the listing.
    pub usage: &'static str,
    /// From the input text and the arguments to the report.
    pub run: fn(&str, &[String]) -> Outcome,
}

/// Every summary, by the name given on the command line.
pub const ALL: &[Entry] = &[
    branch_copy::ENTRY,
    cache_memory::ENTRY,
    contracts::ENTRY,
    mixed_contracts::ENTRY,
    multi_range::ENTRY,
    multi_range_adapt::ENTRY,
    multi_range_kept::ENTRY,
    multi_range_kept::BREAK_EVEN,
    multi_range_kept::HIT_RATES,
    multi_range_kept::STEADY,
    multi_range_memo::ENTRY,
    multi_range_pool::ENTRY,
    multi_range_shift::ENTRY,
    size_reads::ENTRY,
];

pub fn find(name: &str) -> Option<&'static Entry> {
    ALL.iter().find(|entry| entry.name == name)
}

/// The concurrency contracts both contract benchmarks compare, in the order
/// of their numeric `mode` column.
pub const CONTRACTS: [&str; 4] = ["Owner", "External", "Internal", "MVCC"];

const NS_PER_MS: f64 = 1e6;

/// A latency column in nanoseconds, as milliseconds.
///
/// # Errors
///
/// When the text is not an integer.
pub fn millis(text: &str) -> Result<f64, String> {
    Ok(integer(text)? as f64 / NS_PER_MS)
}

/// A field that must be an integer.
///
/// # Errors
///
/// When it is not.
pub fn integer(text: &str) -> Result<i64, String> {
    text.trim()
        .parse()
        .map_err(|_| format!("{text:?} is not an integer"))
}

/// A field that must be a number.
///
/// # Errors
///
/// When it is not.
pub fn number(text: &str) -> Result<f64, String> {
    text.trim()
        .parse()
        .map_err(|_| format!("{text:?} is not a number"))
}

/// Records of a CSV without a header, each with exactly `N` fields.
///
/// # Errors
///
/// When a record has a different number of fields. The message names the line.
pub fn records<const N: usize>(text: &str) -> Result<Vec<[String; N]>, String> {
    table::records(text)
        .into_iter()
        .enumerate()
        .map(|(i, record)| {
            let found = record.len();
            record
                .try_into()
                .map_err(|_| format!("line {} has {found} fields, expected {N}", i + 1))
        })
        .collect()
}

/// An operation count over elapsed seconds.
///
/// # Errors
///
/// When `seconds` is zero.
pub fn rate(operations: f64, seconds: f64) -> Result<f64, String> {
    if seconds == 0.0 {
        return Err("a trial reports zero elapsed time".into());
    }
    Ok(operations / seconds)
}

/// Ascending samples with nearest-rank percentiles: the value at position
/// `ceil(share × n)`, counted from one.
pub struct Distribution(Vec<f64>);

impl Distribution {
    pub fn of(samples: impl IntoIterator<Item = f64>) -> Self {
        Self(sorted(samples))
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Panics on an empty distribution; callers check the sample count first.
    pub fn at(&self, share: f64) -> f64 {
        let position = cast::whole_to_usize((share * self.0.len() as f64).ceil());
        self.0[position - 1]
    }

    pub fn values(&self) -> &[f64] {
        &self.0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fields_and_percentiles() {
        assert_eq!(integer(" 7 "), Ok(7));
        assert!(integer("7.5").is_err());
        assert_eq!(millis("2500000"), Ok(2.5));
        assert_eq!(number("1e-3"), Ok(0.001));
        assert_eq!(rate(128.0, 0.5), Ok(256.0));
        assert!(rate(128.0, 0.0).is_err());
        assert_eq!(records::<2>("a,b\nc,d\n").unwrap()[1], ["c", "d"]);
        assert!(records::<2>("a,b\nc\n").unwrap_err().contains("line 2"));
        let samples = Distribution::of((1..=1024).rev().map(f64::from));
        // ceil(0.95 × 1024) = 973 and ceil(0.99 × 1024) = 1014.
        assert_eq!((samples.at(0.95), samples.at(0.99)), (973.0, 1014.0));
        assert_eq!(Distribution::of([4.0, 2.0]).at(0.5), 2.0);
    }
}
