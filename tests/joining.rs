use persist_collections::{All, Between, Matching, fold, join, map, restrict, sum};
use std::cell::Cell;

#[test]
fn every_binary_relation_on_short_binary_inputs() {
    let lists: Vec<Vec<u8>> = (1u32..32)
        .map(|bits| (0..bits.ilog2()).map(|i| ((bits >> i) & 1) as u8).collect())
        .collect();
    for left in &lists {
        for right in &lists {
            for mask in 0u8..16 {
                let rel = |x: &u8, y: &u8| mask & (1 << (x * 2 + y)) != 0;
                let actual: Vec<_> =
                    join(left.iter().copied(), right.iter().copied(), rel).collect();
                let mut expected = Vec::new();
                for x in left {
                    for y in right {
                        if rel(x, y) {
                            expected.push((*x, *y));
                        }
                    }
                }
                assert_eq!(actual, expected);
            }
        }
    }
}

#[test]
fn streaming_and_empty_inputs() {
    let left = Cell::new(0);
    let right = Cell::new(0);
    let comparisons = Cell::new(0);
    let l = || (0..4).inspect(|_| left.set(left.get() + 1));
    let r = || (0..3).inspect(|_| right.set(right.get() + 1));
    assert_eq!(join([] as [i32; 0], r(), |_, _| true).next(), None);
    assert_eq!(right.get(), 0);
    let mut results = join(l(), r(), |x, y| {
        comparisons.set(comparisons.get() + 1);
        x == y
    });
    assert_eq!((left.get(), right.get()), (0, 0));
    assert_eq!(results.next(), Some((0, 0)));
    assert_eq!((left.get(), right.get(), comparisons.get()), (1, 3, 1));
    assert_eq!(results.collect::<Vec<_>>(), [(1, 1), (2, 2)]);
    assert_eq!((left.get(), right.get(), comparisons.get()), (4, 3, 12));
    let mut empty = join(l(), [] as [i32; 0], |_, _| true);
    assert_eq!(empty.next(), None);
    assert_eq!(empty.next(), None);
    assert_eq!(left.get(), 5);
}

#[test]
fn projected_duplicates_and_noncommutative_fold() {
    struct Order(u32, u64);
    let orders = [Order(1, 3), Order(2, 7), Order(1, 4), Order(1, 0)];
    let ids = vec![1u32, 1, 2, 1];
    let matches = || {
        join(
            restrict(&orders, Matching(|_, o: &Order| o.1 > 0)),
            restrict(&ids, Between(0..3)),
            |(_, order), (_, id)| order.0 == **id,
        )
    };
    assert_eq!(
        fold(map(matches(), |((_, o), _)| o.1), 0, |a, x| a * 10 + x),
        33744
    );
    assert_eq!(sum(map(matches(), |((_, o), _)| o.1)), Ok(21));
    assert_eq!(
        join(
            restrict(&ids, All),
            restrict(&ids, All),
            |(_, x), (_, y)| x == y
        )
        .count(),
        10
    );
}
