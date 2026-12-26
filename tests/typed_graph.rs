use persist_collections::{
    Auto, Constraints, Objective,
    egraph::{Error, Limits},
    logical::typed::{Expression, Plan, graph::Action::*, laws::*, rows},
    rewrite::PredicateCost,
};

fn check<E: Expression>(q: &Plan<E>) -> usize
where
    E::Item: std::fmt::Debug + PartialEq,
{
    let reference = q.execute();
    let g = Auto.saturate_typed(q, 32, Limits::default()).unwrap();
    let mut min = u64::MAX;
    let n = g.visit(|e| {
        assert_eq!(e.execute(), reference, "{:?}", e.actions());
        min = min.min(e.estimate().resources.work_units);
    });
    let best = g.extract(Objective::Cpu, Constraints::default()).unwrap();
    assert_eq!((best.evaluated, best.score), (n, min));
    assert_eq!(best.expression.execute(), reference);
    n
}

#[test]
fn derive_and_forget() {
    let q = domain::<u8>()
        .map_with(Identity)
        .sort()
        .distinct()
        .covers_domain();
    let g = Auto.saturate_typed(&q, 256, Limits::default()).unwrap();
    assert_eq!(
        g.rules().collect::<Vec<_>>(),
        [SkipSort, SkipDistinct, KnownCoverage]
    );
    assert_eq!(check(&q), 5);
    let p = g.extract(Objective::Cpu, Constraints::default()).unwrap();
    assert_eq!(p.expression.actions(), [KnownCoverage]);
    let rev = Checked::<u8, u8, true, true, false>::verify(|x| 255 - x).unwrap();
    let q = domain::<u8>()
        .restrict(|&x| x < 40)
        .map_with(rev)
        .sort()
        .distinct()
        .covers_domain();
    assert_eq!(
        Auto.saturate_typed(&q, 40, Limits::default())
            .unwrap()
            .rules()
            .collect::<Vec<_>>(),
        [SkipDistinct]
    );
    assert_eq!(check(&q), 2);
    let q = domain::<u8>()
        .map(|x| x % 2)
        .distinct()
        .sort()
        .covers_domain();
    assert_eq!(check(&q), 1);
}

#[test]
fn exact_monoids_and_order() {
    let xs = [0u64, u64::MAX, 5, 8];
    let q = rows(&xs)
        .map(|&x| x)
        .map_with(Scale(3))
        .reduce_with(WrappingSum);
    assert_eq!(check(&q), 3);
    let g = Auto.saturate_typed(&q, 4, Limits::default()).unwrap();
    assert_eq!(g.rules().collect::<Vec<_>>(), [Interleaved, FoldBeforeMap]);
    let p = g.extract(Objective::Cpu, Constraints::default()).unwrap();
    assert_eq!(
        p.expression.execute_with_trace().1.map_folds[0].chosen,
        MapFoldOrder::FoldThenMap
    );
    let q = rows(&xs)
        .map(|&x| x)
        .map_with(Scale(3))
        .reduce_with(WrappingProduct);
    assert_eq!(check(&q), 2);
    let q = rows(&["ab", "β", "あ"])
        .map(|s| s.to_string())
        .reduce_with(Concat)
        .map_with(Utf8Bytes);
    assert_eq!(check(&q), 3);
    let g = Auto.saturate_typed(&q, 3, Limits::default()).unwrap();
    assert_eq!(
        g.rules().collect::<Vec<_>>(),
        [OrderedBlocks, MapBeforeFold]
    );
    let q = rows::<u64>(&[])
        .map(|&x| x)
        .map_with(Scale(0))
        .reduce_with(WrappingSum);
    check(&q);
}

#[test]
fn heterogeneous_join_group_and_fusion() {
    let xs = [(1, "a"), (2, "β"), (1, "a")];
    let ys = [(2, 10u64), (1, 11), (1, 12)];
    let hint = PredicateCost {
        work: 1,
        rejects: 200,
    };
    let q = rows(&xs)
        .restrict_independent(hint, |x| x.0 > 0)
        .restrict_independent(hint, |x| !x.1.is_empty())
        .join(rows(&ys), |x| x.0, |y| y.0)
        .group_by(|(x, _)| x.1)
        .fold_groups(String::new(), |a, (_, y)| a + &y.1.to_string());
    assert_eq!(check(&q), 18);
    let q = rows(&xs).join_eq(rows(&ys), |x| x.0, |y| y.0);
    assert_eq!(check(&q), 2);
    let q = rows(&xs)
        .restrict(|x| x.0 > 0)
        .restrict(|x| 10 / x.0 > 1)
        .map(|x| x.1)
        .fold(String::new(), |a, s| a + s);
    assert_eq!(check(&q), 4);
}

#[test]
fn budgets_and_planning_without_execution() {
    let calls = std::cell::Cell::new(0);
    let q = rows(&[1, 2, 3])
        .map(|x| {
            calls.set(calls.get() + 1);
            x * 2
        })
        .fold(0, |a, x| a + x);
    assert!(matches!(
        Auto.saturate_typed(
            &q,
            3,
            Limits {
                expressions: 1,
                ..Default::default()
            }
        ),
        Err(Error::ExpressionLimit)
    ));
    let g = Auto.saturate_typed(&q, 3, Limits::default()).unwrap();
    assert!(matches!(
        g.extract(
            Objective::Cpu,
            Constraints {
                cpu: Some(0),
                ..Default::default()
            }
        ),
        Err(Error::Infeasible)
    ));
    let p = g.extract(Objective::Cpu, Constraints::default()).unwrap();
    assert_eq!(calls.get(), 0);
    assert_eq!(p.expression.execute(), [12]);
    assert_eq!(calls.get(), 3);
}

#[test]
fn group_keys_and_singletons_prove_order_without_declaring_a_law() {
    let q = rows(&[3, 1, 3, 2, 1]).group_by(|x| **x).sort().distinct();
    assert_eq!(check(&q), 8);
    let q = rows(&[3, 1, 3, 2, 1]).count().sort().distinct();
    assert_eq!(check(&q), 4);
}

#[test]
fn dependency_edges() {
    let a = [2u8, 1, 2, 4];
    let b = [(1u8, "a"), (2, "b"), (2, "a"), (2, "b")];
    let c = ["b", "a", "b"];
    let ab = || rows(&a).join(rows(&b), |x| **x, |y| y.0);
    let l = ab().restrict_on(left(|x: &&u8| **x == 2));
    let r = ab().restrict_on(right(|x: &&(u8, &str)| x.1 == "b"));
    let chain = ab().join_on(rows(&c), right(|x: &&(u8, &str)| x.1.to_owned()), |z| {
        (**z).to_owned()
    });
    assert!(
        Auto.saturate_typed(&l, 4, Limits::default())
            .unwrap()
            .rules()
            .any(|x| x == PushLeft)
    );
    assert!(
        Auto.saturate_typed(&r, 4, Limits::default())
            .unwrap()
            .rules()
            .any(|x| x == PushRight)
    );
    assert!(
        Auto.saturate_typed(&chain, 4, Limits::default())
            .unwrap()
            .rules()
            .any(|x| x == Reassociate)
    );
    assert_eq!(check(&l), 4);
    assert_eq!(check(&r), 4);
    assert_eq!(check(&chain), 4);
    assert_eq!(chain.execute().len(), 11);
    let opaque = ab().restrict(|(a, b)| **a == b.0);
    assert_eq!(check(&opaque), 3);
}
