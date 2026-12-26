use persist_collections_proof_kernel::replica::*;

#[test]
fn selection_matches_feasible_minimum() {
    for mask in 0..16 {
        for active in 0..4 {
            for scores in [
                [7, 7, 7, 7],
                [9, 5, 5, 8],
                [u64::MAX, 1, 0, 4],
                [u64::MAX; 4],
            ] {
                let fits = |i: usize| mask & (1 << i) != 0;
                let got = (0..4).fold(None, |best, i| {
                    offer(
                        best,
                        i,
                        scores[i],
                        i == active,
                        if fits(i) { 5 } else { 6 },
                        5,
                    )
                });
                let expected = (0..4)
                    .filter(|&i| fits(i))
                    .min_by_key(|&i| (scores[i], i != active))
                    .map(|i| (i, scores[i]));
                assert_eq!(got, expected);
            }
        }
    }
}

#[test]
fn rebase_rollover_and_saturation() {
    let size = 4096 * 8;
    assert_eq!(page(true, size, 8, 1).payload, size);
    assert_eq!(page(false, size, 8, 1).payload, 4096);
    let last = log(size, 32, size, 1);
    assert_eq!(last.parts, 33);
    let next = log(size, last.parts, last.retained, 1);
    assert_eq!((next.parts, next.retained), (1, size));
    assert_eq!(patch(size, true, size, 1).payload, size);
    assert_eq!(patch(size, false, size, 1).payload, 1);
    for x in [0, 1, 4096, u64::MAX] {
        for y in [0, 1, 4096, u64::MAX] {
            assert_eq!(scale(x, y), x.saturating_mul(y));
            assert_eq!(
                score(x, y, x, y),
                x.saturating_add(y.saturating_mul(4096))
                    .saturating_add(x.saturating_mul(y))
            );
        }
    }
}
