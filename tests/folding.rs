use persist_collections::{FoldOverflow, count, fold, group_by, max, min, sum};

#[test]
fn empty_and_overflow() {
    assert_eq!(fold([], 9, |a, x: u64| a + x), 9);
    assert_eq!(count([] as [(); 0]), Ok(0));
    assert_eq!(sum([]), Ok(0));
    assert_eq!(min([] as [i32; 0]), None);
    assert_eq!(max([] as [i32; 0]), None);
    assert_eq!(sum([u64::MAX - 1, 1, 0]), Ok(u64::MAX));
    assert_eq!(sum([u64::MAX, 1, 0]), Err(FoldOverflow));
    assert_eq!(sum([0, 1, u64::MAX]), Err(FoldOverflow));
}

#[test]
fn first_on_ties_without_cloning() {
    #[derive(Debug)]
    struct Row(i32, char);
    impl PartialEq for Row {
        fn eq(&self, b: &Self) -> bool {
            self.0 == b.0
        }
    }
    impl Eq for Row {}
    impl PartialOrd for Row {
        fn partial_cmp(&self, b: &Self) -> Option<std::cmp::Ordering> {
            Some(self.cmp(b))
        }
    }
    impl Ord for Row {
        fn cmp(&self, b: &Self) -> std::cmp::Ordering {
            self.0.cmp(&b.0)
        }
    }
    let rows = [Row(2, 'a'), Row(1, 'b'), Row(2, 'c'), Row(1, 'd')];
    assert_eq!(max(&rows).unwrap().1, 'a');
    assert_eq!(min(rows).unwrap().1, 'b');
}

#[test]
fn ordered_group_fold_and_counts() {
    let xs = [3, 2, 3, 4, 1];
    let groups = group_by(xs, |x| x % 2);
    let digits = |a: u64, x: &u64| a * 10 + x;
    assert_eq!(fold(&xs, 0, digits), 32341);
    assert_eq!(
        groups.fold_groups(|_| 0, digits).collect::<Vec<_>>(),
        [(&0, 24), (&1, 331)]
    );
    for ((k, vs), (key, n)) in groups.iter().zip(groups.counts()) {
        assert_eq!(k, key);
        assert_eq!(count(vs), Ok(*n));
        assert_eq!(
            sum(vs.iter().copied()),
            sum(xs.into_iter().filter(|x| x % 2 == *k))
        );
    }
    let overflow = group_by([u64::MAX, 2], |x| x % 2);
    assert!(
        overflow
            .iter()
            .all(|(_, xs)| sum(xs.iter().copied()).is_ok())
    );
    assert_eq!(sum(overflow.into_values()), Err(FoldOverflow));
}

#[test]
fn compare_all_small_inputs() {
    for n in 0..=7 {
        for mut code in 0..3usize.pow(n) {
            let xs: Vec<_> = (0..n)
                .map(|_| {
                    let x = [0, 1, u64::MAX][code % 3];
                    code /= 3;
                    x
                })
                .collect();
            assert_eq!(count(&xs), Ok(u64::from(n)));
            let expected = xs.iter().map(|&x| u128::from(x)).sum::<u128>();
            assert_eq!(
                sum(xs.iter().copied()),
                u64::try_from(expected).map_err(|_| FoldOverflow)
            );
            assert_eq!(min(&xs), xs.iter().min());
            assert_eq!(max(&xs), xs.iter().max());
        }
    }
}
