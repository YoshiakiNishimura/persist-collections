use persist_collections::{frequencies, sort, sort_by, top_k};

#[test]
fn all_short_inputs_match_stable_reference() {
    for n in 0..=8 {
        for mut bits in 0..3usize.pow(n) {
            let input: Vec<_> = (0..n)
                .map(|index| {
                    let key = bits % 3;
                    bits /= 3;
                    (key, index)
                })
                .collect();
            let mut expected = input.clone();
            expected.sort_by_key(|x| std::cmp::Reverse(x.0));
            assert_eq!(
                sort_by(input.iter().copied(), |x, y| y.0.cmp(&x.0)),
                expected
            );
            expected.sort();
            assert_eq!(sort(input), expected);
        }
    }
}

#[test]
fn consumes_non_clone_records_and_keeps_ties() {
    struct Row(u32, &'static str);
    let result = sort_by([Row(2, "a"), Row(1, "b"), Row(2, "c")], |x, y| {
        x.0.cmp(&y.0)
    });
    assert_eq!(
        result.into_iter().map(|r| r.1).collect::<Vec<_>>(),
        ["b", "a", "c"]
    );
}

#[test]
fn sorted_frequency_table_agrees_with_top_k() {
    let counts = frequencies((0..4097).map(|n| n % 73));
    let full = sort_by(counts.iter().copied(), |(a, x), (b, y)| {
        y.cmp(x).then(a.cmp(b))
    });
    for k in [0, 1, 16, 73, 74] {
        assert_eq!(top_k(counts.iter().copied(), k), full[..k.min(full.len())]);
    }
}
