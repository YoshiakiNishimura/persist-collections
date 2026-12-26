use persist_collections_proof_kernel::planner::*;

#[test]
fn seek_and_saturation() {
    let max = u64::MAX;
    for n in (0..64)
        .flat_map(|bit| {
            let x = 1u64 << bit;
            [x - 1, x, x + 1]
        })
        .chain([max])
    {
        assert_eq!(
            seek_cost(n),
            (64 - n.saturating_sub(1).leading_zeros()) as u64
        );
    }
    for s in [0, 1, 64, max] {
        for k in [0, 1, max / 2, max] {
            assert_eq!(range_cost(s, k, true, true), s.saturating_add(k));
            assert_eq!(
                range_cost(s, k, false, true),
                s.saturating_add(k.saturating_mul(2))
            );
            assert_eq!(
                range_cost(s, k, false, false),
                s.saturating_mul(2).saturating_add(k)
            );
            for owned in [true, false] {
                let unit = if owned { s.saturating_add(2) } else { 2 };
                assert_eq!(
                    hash_cost(s, k, owned),
                    k.saturating_mul(unit).saturating_add(1)
                );
            }
        }
    }
}

#[test]
fn interpolation_and_scaling() {
    let max = u64::MAX;
    assert_eq!(upper_count(max, 0, max), max);
    assert_eq!(upper_count(max, max, 0), 0);
    assert_eq!(bucket_count(0, max, max, 0, max), max);
    assert_eq!(bucket_count(0, max, max, 1, max - 1), max - 2);
    assert_eq!(bucket_count(4, 4, 1, 4, 4), 1);
    assert_eq!(bucket_count(4, 8, 2, 5, 7), 0);
    assert_eq!(bucket_count(4, 8, 3, 5, 5), 1);
    assert_eq!(bucket_count(4, 8, 3, 9, 8), 0);
    assert_eq!(scale_count(max, max, max), max);
    assert_eq!(scale_count(1, 1, max), 1);
}
