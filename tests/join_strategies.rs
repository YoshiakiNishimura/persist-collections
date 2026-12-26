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
                    let chosen = if mode != Auto {
                        mode
                    } else if has_index {
                        Index
                    } else if sorted {
                        Merge
                    } else {
                        Hash
                    };
                    assert_eq!(plan.strategy(), chosen);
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
    let idx = table.with_index();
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
