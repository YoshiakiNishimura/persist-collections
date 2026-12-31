//! Aggregations over measurements, written as folds over ordered values.
//!
//! The definitions match Python's `statistics` module and the nearest-rank
//! quantiles of the archived notes, so recomputing an archived table gives the
//! archived numbers.
use crate::pyfmt::Num;
use persist_collections::{fold, group_by, sort_by};

/// Ascending copy. `total_cmp` orders every finite measurement like `<`.
pub fn sorted(values: impl IntoIterator<Item = f64>) -> Vec<f64> {
    sort_by(values, |a: &f64, b: &f64| a.total_cmp(b))
}

/// `statistics.median` of floats: the middle value, or the mean of the two.
pub fn median(values: impl IntoIterator<Item = f64>) -> f64 {
    let values = sorted(values);
    assert!(!values.is_empty(), "median of no values");
    let middle = values.len() / 2;
    if values.len() % 2 == 1 {
        values[middle]
    } else {
        (values[middle - 1] + values[middle]) / 2.0
    }
}

/// `statistics.median` of integers. An odd count keeps the integer; an even
/// count divides and becomes a float, which changes how the result prints.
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

/// `statistics.mean` of integers: the exact sum divided once.
pub fn mean_int(values: impl IntoIterator<Item = i64>) -> f64 {
    let (total, count) = fold(values, (0i128, 0u64), |(total, count), x| {
        (total + i128::from(x), count + 1)
    });
    assert!(count > 0, "mean of no values");
    total as f64 / count as f64
}

/// The value at nearest rank `numerator / denominator` of ascending values:
/// index `ceil(n * numerator / denominator) - 1`.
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
