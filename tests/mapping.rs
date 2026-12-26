use persist_collections::{
    All, AssociateKey, Auto, Between, FullScan, HashIndex, HashLookup, Matching, One, OrderedRange,
    PersistentBPlusTree, RecordPredicate::*, count, fold, map, restrict, sum,
};
use std::cell::Cell;

#[test]
fn lazy_order_and_collisions() {
    let xs = vec![10, 21, 32, 43, 54];
    let visits = Cell::new(0);
    let projections = Cell::new(0);
    let mut iter = map(
        restrict(
            &xs,
            Matching(|_: usize, x: &i32| {
                visits.set(visits.get() + 1);
                *x % 2 == 1
            }),
        ),
        |(_, x)| {
            projections.set(projections.get() + 1);
            x % 2
        },
    );
    assert_eq!(visits.get(), 0);
    assert_eq!(iter.next(), Some(1));
    assert_eq!((visits.get(), projections.get()), (2, 1));
    assert_eq!(iter.collect::<Vec<_>>(), [1]);
    assert_eq!((visits.get(), projections.get()), (5, 2));
    assert_eq!(count(map(restrict(&xs, All), |_| 0)), Ok(5));
}

#[test]
fn composition_and_empty_input() {
    let xs = [3_u64, 1, 3, 2];
    let selected = || restrict(&xs, Between(1..4));
    let nested = map(map(selected(), |(i, x)| (i, *x)), |(i, x)| i as u64 + x);
    assert!(nested.eq(map(selected(), |(i, x)| i as u64 + x)));
    assert_eq!(
        fold(map(selected(), |(_, x)| *x), 0, |a, x| a * 10 + x),
        132
    );
    assert_eq!(
        fold(map(restrict(&xs, One(9)), |(_, x)| *x), 7, |a, x| a + x),
        7
    );
    assert_eq!(sum(map(restrict(&xs, All), |(_, x)| *x)), Ok(9));
    struct Token(String);
    assert_eq!(map([Token("a".into())], |x| x.0).next().unwrap(), "a");
}

#[test]
fn query_paths_agree_after_non_injective_projection() -> std::io::Result<()> {
    let mut tree = PersistentBPlusTree::new();
    for i in (0..128u64).rev() {
        tree.associate_key(i, if i % 2 == 0 { "even" } else { "odd" })?;
    }
    let idx = HashIndex::build(&tree);
    let p = IdBetween(4..=12).and(TextEq("even"));
    macro_rules! check {
        ($strategy:expr) => {{
            let rows = restrict(&idx, p.clone().using($strategy));
            let digits = map(rows, |(id, _)| id % 4);
            assert_eq!(fold(digits, 1, |a, b| a * 10 + b), 102020);
        }};
    }
    check!(FullScan);
    check!(OrderedRange);
    check!(HashLookup);
    check!(Auto);
    Ok(())
}
