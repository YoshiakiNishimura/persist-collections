use persist_collections::{
    Auto,
    logical::typed::{
        laws::{MapFoldOrder::*, *},
        rows,
    },
};

#[test]
fn wrapping_scale_both_orders_and_ties() {
    let values = [u64::MAX, 2, 3, 0, u64::MAX - 1, 42, 17];
    for len in 0..=values.len() {
        for factor in [0, 1, 2, 7, u64::MAX] {
            let xs = &values[..len];
            let a = rows(xs)
                .map(|&x| x)
                .map_with(Scale(factor))
                .reduce_with(WrappingSum);
            let b = rows(xs)
                .map(|&x| x)
                .reduce_with(WrappingSum)
                .map_with(Scale(factor));
            let expected = xs
                .iter()
                .fold(0u64, |acc, x| acc.wrapping_add(x.wrapping_mul(factor)));
            let (left, l) = Auto.optimize(&a).execute_with_trace();
            let (right, r) = Auto.optimize(&b).execute_with_trace();
            assert_eq!(left, [expected]);
            assert_eq!(right, left);
            assert_eq!(left, a.execute());
            assert_eq!(right, b.execute());
            assert_eq!(
                l.map_folds[0].chosen,
                if len > 1 { FoldThenMap } else { MapThenFold }
            );
            assert_eq!(
                r.map_folds[0].chosen,
                if len == 0 { MapThenFold } else { FoldThenMap }
            );
        }
    }
}

#[test]
fn lengths_avoid_concatenation_and_compose() {
    let texts = ["", "日本語", "🦀", "e\u{301}", "日本語"];
    for n in 0..=texts.len() {
        let q = rows(&texts[..n])
            .map(|s| s.to_string())
            .reduce_with(Concat)
            .map_with(Utf8Bytes);
        let (answer, t) = Auto.optimize(&q).execute_with_trace();
        assert_eq!(answer, q.execute());
        assert_eq!(answer, [texts[..n].concat().len() as u64]);
        assert_eq!(t.map_folds[0].chosen, MapThenFold);
        let q = rows(&texts[..n])
            .map(|s| s.to_string())
            .map_with(Then(Utf8Bytes, Scale(3)))
            .reduce_with(WrappingSum);
        let (answer, t) = Auto.optimize(&q).execute_with_trace();
        assert_eq!(answer, q.execute());
        assert_eq!(answer, [3 * texts[..n].concat().len() as u64]);
        assert_eq!(t.map_folds.len(), 1);
    }
}

#[test]
fn no_law_for_another_operation_or_an_opaque_closure() {
    for xs in [&[][..], &[3u64, 5][..]] {
        let q = rows(xs)
            .map(|&x| x)
            .map_with(Scale(2))
            .reduce_with(WrappingProduct);
        let r = rows(xs)
            .map(|&x| x)
            .reduce_with(WrappingProduct)
            .map_with(Scale(2));
        let (a, ta) = Auto.optimize(&q).execute_with_trace();
        let (b, tb) = Auto.optimize(&r).execute_with_trace();
        assert_eq!(a, q.execute());
        assert_eq!(b, r.execute());
        assert_ne!(a, b);
        assert!(ta.map_folds.is_empty() && tb.map_folds.is_empty());
    }
    let q = rows(&[1u64, 2]).map(|&x| x + 1).reduce_with(WrappingSum);
    let (a, t) = Auto.optimize(&q).execute_with_trace();
    assert_eq!(a, [5]);
    assert!(t.map_folds.is_empty());
    let q = rows(&[1u64, 2])
        .map(|&x| x)
        .map_with(Scale(2))
        .fold(10, |a, x| a + x);
    let (a, t) = Auto.optimize(&q).execute_with_trace();
    assert_eq!(a, [16]);
    assert!(t.map_folds.is_empty());
}

#[test]
fn saturated_work_stays_in_original_order() {
    let law = Scale::homomorphism().unwrap();
    for requested in [MapThenFold, FoldThenMap] {
        let d = Auto.explain_map_fold(&law, u64::MAX, requested);
        assert_eq!(d.chosen, requested);
        assert_eq!(d.map_then_fold_work, u64::MAX);
        assert_eq!(d.fold_then_map_work, u64::MAX);
    }
}
