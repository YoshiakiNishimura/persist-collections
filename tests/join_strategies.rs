use persist_collections::{
    All, JoinStrategy::*, JoinTable, Matching, fold, join, join_with, map, restrict,
};

#[test]
fn exhaustive_paths_preserve_original_positions() {
    let lists: Vec<_> = (1u32..32)
        .map(|n| {
            (0..n.ilog2())
                .map(|i| (i, (n >> i) & 1))
                .collect::<Vec<_>>()
        })
        .collect();
    for right in &lists {
        let plain = JoinTable::new(right.iter().copied(), |x| x.1);
        let indexed = JoinTable::new(right.iter().copied(), |x| x.1).with_index();
        for left in &lists {
            let expected: Vec<_> = join(left.iter().copied(), right.iter().copied(), |x, y| {
                x.1 == y.1
            })
            .collect();
            let sorted = left.windows(2).all(|w| w[0].1 <= w[1].1)
                && right.windows(2).all(|w| w[0].1 <= w[1].1);
            for (table, has_index) in [(&plain, false), (&indexed, true)] {
                for mode in [Auto, NestedLoop, Hash, Merge, Index] {
                    let result = table.plan(left.iter().copied(), |x| x.1, mode);
                    if (mode == Index && !has_index) || (mode == Merge && !sorted) {
                        assert!(result.is_err());
                        continue;
                    }
                    let plan = result.unwrap();
                    if mode == Auto {
                        let costs = plan.costs().unwrap();
                        assert_eq!(costs.matches, expected.len() as u64);
                        assert_eq!(costs.index.is_some(), has_index);
                        assert_eq!(costs.merge.is_some(), sorted);
                        let best = [
                            (NestedLoop, Some(costs.nested)),
                            (Merge, costs.merge),
                            (Index, costs.index),
                            (Hash, costs.hash),
                        ]
                        .into_iter()
                        .filter_map(|(path, c)| Some((path, c?.work_units)))
                        .min_by_key(|p| p.1)
                        .unwrap();
                        assert_eq!(plan.strategy(), best.0);
                    } else {
                        assert!(plan.costs().is_none());
                        assert_eq!(plan.strategy(), mode);
                    }
                    assert_eq!(plan.properties().ordered, sorted);
                    for _ in 0..2 {
                        assert!(
                            plan.iter()
                                .map(|(x, y)| (*x, *y))
                                .eq(expected.iter().copied())
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn predicate_and_order_only_gates() {
    for path in [Hash, Merge, Index] {
        assert!(join_with([1], [2], |x, y| x < y, path).is_err());
    }
    assert_eq!(
        join_with([1, 4], [2], |x, y| x < y, Auto)
            .unwrap()
            .collect::<Vec<_>>(),
        [(1, 2)]
    );
    #[derive(Ord, PartialOrd, Eq, PartialEq, Clone)]
    struct Key(u32);
    let table = JoinTable::new([3, 1], |x| Key(*x));
    assert!(table.plan_ordered([1], |x| Key(*x), Hash).is_err());
    assert_eq!(
        table
            .plan_ordered([1], |x| Key(*x), Auto)
            .unwrap()
            .strategy(),
        NestedLoop
    );
    let idx = JoinTable::new(0..100, |x| Key(*x)).with_index();
    assert_eq!(
        idx.plan_ordered([1], |x| Key(*x), Auto).unwrap().strategy(),
        Index
    );
}

#[test]
fn stable_duplicate_runs_and_composition() {
    let left = vec![0, 2, 2, 5, 8, 9];
    let right = [1, 2, 2, 4, 5, 6, 9];
    let table = JoinTable::new(restrict(&right, All), |(_, v)| **v).with_index();
    for path in [Hash, Merge, Index, NestedLoop, Auto] {
        let plan = table
            .plan(
                restrict(&left, Matching(|_, v: &i32| *v > 0)),
                |(_, v)| **v,
                path,
            )
            .unwrap();
        let ids = map(plan.iter(), |(_, (i, _))| *i);
        assert_eq!(fold(ids, 0, |a, x| a * 10 + x), 121246);
    }
}

#[test]
fn stale_histogram_changes_plan_only() -> std::io::Result<()> {
    use persist_collections::{AssociateKey, Auto as Optimizer, Histogram, PersistentBPlusTree};
    let mut source = PersistentBPlusTree::new();
    source.associate_key(1u64, "old")?;
    let stale = Histogram::analyze(&source);
    let right = ["x", "x", "a", "y", "x", "x"];
    let left = ["x", "y", "x", "x"];
    let table = JoinTable::new(right, |s| *s);
    let sampled = table.plan(left, |s| *s, Auto).unwrap();
    let old = Optimizer
        .with_statistics(&stale)
        .plan_join(&table, left, |s| *s);
    assert_eq!((old.costs().unwrap().matches, old.strategy()), (0, Hash));
    assert_eq!(
        (sampled.costs().unwrap().matches, sampled.strategy()),
        (13, NestedLoop)
    );
    for plan in [old, sampled] {
        assert!(
            plan.iter()
                .map(|(a, b)| (*a, *b))
                .eq(join(left, right, |x, y| x == y))
        );
    }
    Ok(())
}

#[test]
fn optimizer_handles_saturation_and_samples() {
    use persist_collections::{Auto as Optimizer, JoinProperties};
    let p = JoinProperties {
        equality: true,
        hashable: true,
        ordered: true,
        indexed: true,
    };
    let costs = Optimizer.explain_join(p, u64::MAX, u64::MAX, u64::MAX);
    assert_eq!(costs.cheapest(), NestedLoop);
    let table = JoinTable::new([0; 300], |x| *x).with_index();
    let plan = table.plan([0; 200], |x| *x, Auto).unwrap();
    assert_eq!(plan.costs().unwrap().matches, 60000);
    assert_eq!(plan.strategy(), Merge);
    assert_eq!(plan.iter().count(), 60000);
}
