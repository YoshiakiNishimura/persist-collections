use persist_collections_proof_kernel::planner::*;

#[test]
fn ties_and_absent_paths() {
    use AccessPath::*;
    let max = u64::MAX;
    for (r, h, expected) in [
        (None, None, FullScan),
        (Some(max), Some(max), FullScan),
        (Some(0), Some(0), OrderedRange),
        (None, Some(0), HashLookup),
        (Some(1), Some(0), HashLookup),
    ] {
        assert_eq!(
            choose_path(SearchMode::Auto, max, r, h, true, false),
            expected
        );
    }
}

#[test]
fn unsafe_or_missing_hash_falls_back() {
    for (eq, pending, indexed, reason) in [
        (false, true, false, HashUnavailable::NoEquality),
        (true, true, false, HashUnavailable::PendingMaintenance),
        (true, true, true, HashUnavailable::PendingMaintenance),
        (true, false, false, HashUnavailable::NoIndex),
    ] {
        assert_eq!(hash_reason(eq, pending, indexed), Some(reason));
        for mode in [SearchMode::Auto, SearchMode::HashLookup] {
            assert_eq!(
                choose_path(mode, 10, None, indexed.then_some(0), eq, pending),
                AccessPath::FullScan
            );
        }
    }
}

#[test]
fn estimates_are_bounded() {
    assert_eq!(candidate_count(10, true, Some(0)), 10);
    assert_eq!(candidate_count(10, false, Some(u64::MAX)), 10);
    assert_eq!(candidate_count(10, false, Some(0)), 0);
    assert_eq!(candidate_count(10, false, None), 10);
}
