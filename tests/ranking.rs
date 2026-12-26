use persist_collections::{frequencies, top_k};
use std::collections::BTreeMap;

#[test]
fn grouped_top_k_matches_full_sort() {
    for len in 0..=7 {
        for mut bits in 0..3usize.pow(len) {
            let values: Vec<_> = (0..len)
                .map(|_| {
                    let value = ["", "あ", "a"][bits % 3];
                    bits /= 3;
                    value
                })
                .collect();
            let mut counts = BTreeMap::new();
            for v in &values {
                *counts.entry(*v).or_insert(0u64) += 1;
            }
            let mut expected: Vec<_> = counts.into_iter().collect();
            let actual = frequencies(values);
            assert_eq!(actual, expected);
            expected.sort_by_key(|(key, n)| (std::cmp::Reverse(*n), *key));
            for k in [0, 1, 2, 3, usize::MAX] {
                assert_eq!(
                    top_k(actual.iter().copied(), k),
                    expected[..k.min(expected.len())]
                );
                assert_eq!(
                    top_k(actual.iter().rev().copied(), k),
                    expected[..k.min(expected.len())]
                );
            }
        }
    }
}

#[test]
fn ranking_preserves_multiplicity_and_extreme_scores() {
    let input = [(3, 0), (2, u64::MAX), (1, u64::MAX), (1, u64::MAX), (1, 0)];
    assert_eq!(
        top_k(input, 4),
        [(1, u64::MAX), (1, u64::MAX), (2, u64::MAX), (1, 0)]
    );
}
