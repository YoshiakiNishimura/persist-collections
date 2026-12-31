use persist_collections::{
    logical::typed::{
        ascending_pairs,
        graph::Action,
        laws::{Properties, Scale},
        range, rows, scan,
    },
    *,
};
fn strict() -> Properties {
    Properties {
        unique: true,
        ascending: true,
        complete: false,
    }
}
fn check<C: OrderedAddresses>(c: &C, order: IterationOrder)
where
    C::Address: Ord,
{
    assert_eq!(C::SHAPE.order, order);
    assert_eq!(scan(c).properties(), strict());
    assert_eq!(range(c, ..).properties(), strict());
    let full = scan(c).execute_ordered();
    let selected = range(c, ..).restrict(|_| true).execute_ordered();
    assert!(full.as_slice().windows(2).all(|w| w[0].0 < w[1].0));
    assert_eq!(full.as_slice().len(), selected.as_slice().len());
    for (key, value) in full.as_slice() {
        assert!(std::ptr::eq(*value, *selected.get(key).unwrap()));
        assert!(std::ptr::eq(*value, c.at(key.clone()).unwrap()));
    }
}
#[test]
fn addresses_are_strict_even_for_duplicate_values() -> std::io::Result<()> {
    use IterationOrder::*;
    check(&vec![2, 2, 1], Position);
    check(&[2, 2, 1], Position);
    check(&AggregationTree::new([2, 2, 1], Minimum), Position);
    check(&Incremental::new(vec![2, 2, 1], Scale(2))?, Position);
    let mut ids = IdRecords::empty();
    for t in ["x", "x", "a"] {
        ids.apply(ids.prepare_insert(t.into())?)?;
    }
    check(&ids, AscendingId);
    check(&HashIndex::build(&ids), AscendingId);
    check(&Maintained::new(ids, Maintenance::Immediate), AscendingId);
    Ok(())
}
#[test]
fn strict_keys_survive_folds_and_merge() {
    let xs = [2, 1, 2, 0];
    let q = rows(&xs)
        .group_by(|x| **x)
        .restrict(|(k, _)| *k != 0)
        .fold_groups(0, |s, v| s + *v);
    assert_eq!(q.properties(), strict());
    let labels = ["a", "b", "c"];
    let m = q.merge_join(range(&labels, 1..));
    assert_eq!(m.properties(), strict());
    let result = Auto.optimize(&m).execute_ordered();
    assert_eq!(result.get(&2), Some(&(4, &"c")));
    assert_eq!(result.plan().properties(), strict());
    assert_eq!(result.plan().map(|x| x).properties(), Properties::default());
    let sorted = m.sort().distinct();
    let g = Auto
        .saturate_typed(&sorted, 4, egraph::Limits::default())
        .unwrap();
    assert!(g.rules().any(|r| r == Action::SkipSort));
    assert!(g.rules().any(|r| r == Action::SkipDistinct));
    g.visit(|e| assert_eq!(e.execute(), sorted.execute()));
}
#[test]
fn key_order_is_not_row_order() {
    assert!(ascending_pairs(&[(3, 1), (1, 2)]).is_none());
    let x = [(1, 9), (1, 2), (3, 0)];
    let y = [(0, 0), (1, 7), (1, 4), (2, 0)];
    let q = ascending_pairs(&x)
        .unwrap()
        .merge_join(ascending_pairs(&y).unwrap());
    assert_eq!(q.properties(), Properties::default());
    let expected = x
        .iter()
        .flat_map(|(k, a)| {
            y.iter()
                .filter(move |r| r.0 == *k)
                .map(move |(_, b)| (k, (a, b)))
        })
        .collect::<Vec<_>>();
    assert_eq!(q.execute(), expected);
    let sorted = q.sort();
    let g = Auto
        .saturate_typed(&sorted, 4, egraph::Limits::default())
        .unwrap();
    assert!(!g.rules().any(|r| r == Action::SkipSort));
    g.visit(|e| assert_eq!(e.execute(), sorted.execute()));
    let input = [(1, vec![1]), (1, vec![2])];
    let q = rows(&input)
        .map(|x| x.clone())
        .sort()
        .distinct()
        .fold_groups(0, |a, v| a + v);
    assert_eq!(q.properties(), Properties::default());
}

#[test]
fn auto_uses_proven_keys_with_duplicate_runs() {
    let l = [(1, 2), (1, 1), (2, 3), (4, 0)];
    let r = [(1, 5), (1, 3), (3, 3), (4, 4)];
    let q = ascending_pairs(&l)
        .unwrap()
        .restrict(|_| true)
        .join_keys(ascending_pairs(&r).unwrap());
    let (got, trace) = Auto.optimize(&q).execute_with_trace();
    assert_eq!(got, q.execute());
    assert_eq!(got.len(), 5);
    assert_eq!(trace.joins[0].0, JoinStrategy::Merge);
}
