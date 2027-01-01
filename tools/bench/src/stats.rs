//! Aggregations over measurements, written as folds over ordered values.
//!
//! The definitions match Python's `statistics` module and the nearest-rank
//! quantiles of the archived notes, so recomputing an archived table gives the
//! archived numbers.

#![expect(
    clippy::cast_precision_loss,
    reason = "medians and means of measured integers are reported as floating point"
)]
use crate::pyfmt::Num;
use persist_collections::{fold, group_by, sort_by};

/// Ascending copy. `total_cmp` orders every finite measurement like `<`.
pub fn sorted(values: impl IntoIterator<Item = f64>) -> Vec<f64> {
    sort_by(values, |a: &f64, b: &f64| a.total_cmp(b))
}

/// `statistics.median` of floats: the middle value, or the mean of the two.
///
/// # Panics
///
/// When there are no values.
pub fn median(values: impl IntoIterator<Item = f64>) -> f64 {
    let values = sorted(values);
    assert!(!values.is_empty(), "median of no values");
    let middle = values.len() / 2;
    if values.len() % 2 == 1 {
        values[middle]
    } else {
        f64::midpoint(values[middle - 1], values[middle])
    }
}

/// `statistics.median` of integers. An odd count keeps the integer; an even
/// count divides and becomes a float, which changes how the result prints.
///
/// # Panics
///
/// When there are no values.
pub fn median_int(values: impl IntoIterator<Item = i64>) -> Num {
    let mut values: Vec<i64> = values.into_iter().collect();
    assert!(!values.is_empty(), "median of no values");
    values.sort_unstable();
    let middle = values.len() / 2;
    if values.len() % 2 == 1 {
        Num::Int(values[middle])
    } else {
        Num::Float((values[middle - 1] + values[middle]) as f64 / 2.0)
    }
}

/// `sum(values)` of floats, added left to right.
pub fn sum(values: impl IntoIterator<Item = f64>) -> f64 {
    fold(values, 0.0, |total, x| total + x)
}

/// `sum(values)` of floats as CPython 3.12 and later compute it: Neumaier
/// compensated summation, which adds the accumulated rounding error back at
/// the end. The archive was drawn with it, so a sum of many measurements can
/// differ from [`sum`] in the last digit.
pub fn sum_compensated(values: impl IntoIterator<Item = f64>) -> f64 {
    let (total, lost) = fold(values, (0.0f64, 0.0f64), |(total, lost), x| {
        let next = total + x;
        let error = if total.abs() >= x.abs() {
            (total - next) + x
        } else {
            (x - next) + total
        };
        (next, lost + error)
    });
    // An overflowed sum keeps its infinity rather than becoming NaN.
    if lost != 0.0 && lost.is_finite() {
        total + lost
    } else {
        total
    }
}

/// `max(values)` of floats. An empty input gives negative infinity; callers
/// check the shape of their table first.
pub fn largest(values: impl IntoIterator<Item = f64>) -> f64 {
    fold(values, f64::NEG_INFINITY, f64::max)
}

/// `min(values)` of floats. An empty input gives positive infinity.
pub fn smallest(values: impl IntoIterator<Item = f64>) -> f64 {
    fold(values, f64::INFINITY, f64::min)
}

/// `statistics.mean` of integers: the exact sum divided once.
///
/// # Panics
///
/// When there are no values.
pub fn mean_int(values: impl IntoIterator<Item = i64>) -> f64 {
    let (total, count) = fold(values, (0i128, 0u64), |(total, count), x| {
        (total + i128::from(x), count + 1)
    });
    assert!(count > 0, "mean of no values");
    total as f64 / count as f64
}

/// The value at nearest rank `numerator / denominator` of ascending values:
/// index `ceil(n * numerator / denominator) - 1`.
///
/// # Panics
///
/// When there are no values, or the rank is not a fraction between 0 and 1.
pub fn nearest_rank<T: Copy>(ascending: &[T], numerator: usize, denominator: usize) -> T {
    assert!(!ascending.is_empty() && numerator <= denominator && denominator > 0);
    ascending[(numerator * ascending.len()).saturating_sub(1) / denominator]
}

/// Group measurements by a key and reduce each class, keeping key order.
pub fn summarize<V, K: Ord + Clone, A>(
    values: impl IntoIterator<Item = V>,
    key: impl Fn(&V) -> K,
    initial: impl Fn(&K) -> A,
    step: impl Fn(A, &V) -> A,
) -> Vec<(K, A)> {
    group_by(values, key)
        .fold_groups(initial, step)
        .map(|(key, total)| (key.clone(), total))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn agrees_with_the_statistics_module() {
        assert_eq!(median([3.0, 1.0, 2.0]), 2.0);
        assert_eq!(median([4.0, 1.0, 2.0, 3.0]), 2.5);
        assert_eq!(median_int([5, 1, 3]), Num::Int(3));
        assert_eq!(median_int([1, 2]), Num::Float(1.5));
        assert_eq!(median_int([1, 3]).to_string(), "2.0");
        assert_eq!(mean_int([1, 2, 4]), 7.0 / 3.0);
        // Each expected value is what CPython 3.14 returns for the same list.
        let mixed = [0.1, 0.2, 0.3, 1e16, 1.0, -1e16, 0.7];
        assert_eq!(sum_compensated(mixed), 2.3);
        assert_eq!(sum(mixed), 0.7);
        assert_eq!(sum_compensated([0.1; 10]), 1.0);
        assert_eq!(sum([0.1; 10]), 0.999_999_999_999_999_9);
        assert_eq!(sum_compensated([1e308, 1e308, -1e308]), f64::INFINITY);
        assert_eq!(largest([1.0, 3.0, 2.0]), 3.0);
        assert_eq!(smallest([1.0, 3.0, 2.0]), 1.0);
        let ascending: Vec<u32> = (1..=200).collect();
        // (99*len-1)//100 and (len*99-1)//100 in the archived scripts.
        assert_eq!(nearest_rank(&ascending, 99, 100), 198);
        assert_eq!(nearest_rank(&ascending[..128], 99, 100), 127);
        assert_eq!(nearest_rank(&ascending[..1], 99, 100), 1);
        let totals = summarize(
            [("b", 1), ("a", 2), ("b", 3)],
            |r| r.0,
            |_| 0,
            |t, r| t + r.1,
        );
        assert_eq!(totals, [("a", 2), ("b", 4)]);
    }
}
