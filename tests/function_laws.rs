use persist_collections::{
    Auto,
    logical::typed::{laws::*, rows},
};
use std::collections::BTreeSet;

#[test]
fn frozen_evidence_and_failures() {
    type Bijection = Checked<u8, u8, true, true, false>;
    let mut calls = 0;
    let reverse = Bijection::verify(|x| {
        calls += 1;
        255 - x
    })
    .unwrap();
    let q = domain::<u8>()
        .map_with(Then(reverse, Identity))
        .distinct()
        .sort();
    assert_eq!(calls, 256);
    let (xs, trace) = Auto.optimize(&q).execute_with_trace();
    assert_eq!(xs, q.execute());
    assert_eq!(xs, (0..=255).collect::<Vec<_>>());
    assert_eq!(trace.rewrites, [Rewrite::SkipDistinct]);
    assert_eq!(calls, 256);
    assert!(matches!(
        Checked::<u8, bool, true, false, false>::verify(|x| x > 0),
        Err(Violation::Injectivity)
    ));
    assert!(matches!(
        Checked::<bool, u8, false, true, false>::verify(u8::from),
        Err(Violation::Surjectivity)
    ));
    assert!(matches!(
        Checked::<u8, u8, false, false, true>::verify(|x| 255 - x),
        Err(Violation::Monotonicity)
    ));
}

#[test]
fn complete_input_required_for_surjection() {
    let threshold = || Checked::<u8, bool, false, true, true>::verify(|x| x >= 128).unwrap();
    let q = domain::<u8>().map_with(threshold()).sort().distinct();
    let (xs, t) = Auto.optimize(&q).execute_with_trace();
    assert_eq!(xs, [false, true]);
    assert_eq!(xs, q.execute());
    assert_eq!(t.rewrites, [Rewrite::SkipSort]);
    let full = q.covers_domain();
    assert_eq!(full.execute(), [true]);
    let (answer, t) = Auto.optimize(&full).execute_with_trace();
    assert_eq!(answer, [true]);
    assert_eq!(t.rewrites, [Rewrite::KnownCoverage]);
    let partial = domain::<u8>()
        .restrict(|&x| x < 50)
        .map_with(threshold())
        .covers_domain();
    let (answer, t) = Auto.optimize(&partial).execute_with_trace();
    assert_eq!(answer, [false]);
    assert!(t.rewrites.is_empty());
    assert_eq!(partial.execute(), answer);
}

#[test]
fn structural_capabilities_and_opaque_maps() {
    let q = ordered_set(&BTreeSet::from([4, 1, 2]))
        .map_with(Then(Widen, Identity))
        .sort()
        .distinct();
    let (xs, t) = Auto.optimize(&q).execute_with_trace();
    assert_eq!(xs, [1, 2, 4]);
    assert_eq!(xs, q.execute());
    assert_eq!(t.rewrites.len(), 2);
    let q = addresses(&["x", "x", "y"])
        .map_with(Identity)
        .distinct()
        .sort();
    let (ids, t) = Auto.optimize(&q).execute_with_trace();
    assert_eq!(ids, [0, 1, 2]);
    assert_eq!(t.rewrites.len(), 2);
    let q = domain::<u8>().map(|x| x.is_multiple_of(3)).distinct();
    let (xs, t) = Auto.optimize(&q).execute_with_trace();
    assert_eq!(xs, [true, false]);
    assert!(t.rewrites.is_empty());
    assert_eq!(xs, q.execute());
}

#[test]
fn ordered_and_commutative_reductions() {
    for n in 0..32 {
        let xs: Vec<_> = (0..n).map(|i| u64::MAX - i).collect();
        let sum = rows(&xs).map(|&x| x).reduce_with(WrappingSum);
        let concat = rows(&xs).map(|x| format!("{x}/")).reduce_with(Concat);
        let (total, t) = Auto.optimize(&sum).execute_with_trace();
        let (text, c) = Auto.optimize(&concat).execute_with_trace();
        assert_eq!(total, sum.execute());
        assert_eq!(text, concat.execute());
        if n >= 2 {
            assert_eq!(t.rewrites, [Rewrite::Interleaved]);
            assert_eq!(c.rewrites, [Rewrite::OrderedBlocks]);
        } else {
            assert!(t.rewrites.is_empty() && c.rewrites.is_empty());
        }
    }
}
