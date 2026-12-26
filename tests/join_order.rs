use persist_collections::{
    AssociateKey, Auto, Histogram, JoinOrderError, JoinTable, PersistentBPlusTree,
};

fn permutations(p: &mut [usize], start: usize, f: &mut impl FnMut(&[usize])) {
    if start == p.len() {
        f(p);
        return;
    }
    for i in start..p.len() {
        p.swap(start, i);
        permutations(p, start + 1, f);
        p.swap(start, i);
    }
}

#[test]
fn every_order_agrees_with_cartesian_filter_and_dp_finds_minimum() {
    for seed in 0..16 {
        let inputs: Vec<Vec<usize>> = (0..4)
            .map(|t| {
                let mut keys: Vec<_> = (0..(seed + 2 * t) % 8)
                    .map(|j| (j * j + seed + t) % 3)
                    .collect();
                if seed >= 8 {
                    keys.extend([0, 1, 0]);
                }
                if seed % 2 == 1 || t == 0 {
                    keys.sort();
                }
                keys
            })
            .collect();
        let tables: Vec<_> = inputs
            .iter()
            .enumerate()
            .map(|(t, ks)| {
                let table = JoinTable::new(ks.iter().copied(), |k| *k);
                if (seed + t) % 2 == 0 {
                    table.with_index()
                } else {
                    table
                }
            })
            .collect();
        let mut expected = Vec::new();
        for (a, x) in inputs[0].iter().enumerate() {
            for (b, y) in inputs[1].iter().enumerate() {
                for (c, z) in inputs[2].iter().enumerate() {
                    for (d, w) in inputs[3].iter().enumerate() {
                        if x == y && y == z && z == w {
                            expected.push(vec![a, b, c, d]);
                        }
                    }
                }
            }
        }
        let mut min = u64::MAX;
        permutations(&mut [0, 1, 2, 3], 0, &mut |p| {
            let plan = Auto.joins_in_order(&tables, p).unwrap();
            assert!(plan.order().eq(p.iter().copied()));
            assert_eq!(plan.positions(), expected);
            assert_eq!(
                plan.steps().last().unwrap().costs.matches,
                expected.len() as u64
            );
            min = min.min(plan.estimated_work());
        });
        let plan = Auto.plan_joins(&tables).unwrap();
        assert_eq!(plan.estimated_work(), min);
        assert_eq!(plan.positions(), expected);
    }
}

#[test]
fn selective_join_avoids_large_intermediate() {
    let tables = [
        JoinTable::new(0..100, |i| i % 2),
        JoinTable::new(0..100, |i| i % 2),
        JoinTable::new([2], |i| *i),
    ];
    let baseline = Auto.joins_in_order(&tables, &[0, 1, 2]).unwrap();
    let plan = Auto.plan_joins(&tables).unwrap();
    assert_eq!(baseline.steps()[0].costs.matches, 5000);
    assert_eq!(plan.steps()[0].costs.matches, 0);
    assert!(plan.estimated_work() < baseline.estimated_work());
    assert!(plan.execute().is_empty());
}

#[test]
fn stale_statistics_do_not_drop_occurrences() -> std::io::Result<()> {
    let mut old = PersistentBPlusTree::new();
    old.associate_key(1u64, "old")?;
    let stats = [
        Histogram::analyze(&old),
        Histogram::analyze(&old),
        Histogram::analyze(&old),
    ];
    let tables = [
        JoinTable::new([("x", 1), ("y", 2), ("x", 3)], |r| r.0),
        JoinTable::new([("x", 4), ("x", 5)], |r| r.0).with_index(),
        JoinTable::new([("x", 6), ("x", 6)], |r| r.0),
    ];
    let plan = Auto.with_statistics(&stats).plan_joins(&tables).unwrap();
    assert_eq!(plan.steps()[0].costs.matches, 0);
    assert_eq!(
        plan.positions(),
        Auto.plan_joins(&tables).unwrap().positions()
    );
    let out = plan.execute();
    assert_eq!(out.len(), 8);
    assert_eq!(out[7], vec![&("x", 3), &("x", 5), &("x", 6)]);
    Ok(())
}

#[test]
fn bounds_and_invalid_orders() {
    let tables: Vec<_> = (0..13).map(|_| JoinTable::new([0; 128], |v| *v)).collect();
    for n in [0, 1, 13] {
        assert!(matches!(
            Auto.plan_joins(&tables[..n]),
            Err(JoinOrderError::InputCount)
        ));
    }
    for p in [&[0, 0][..], &[0, 2], &[1]] {
        assert!(matches!(
            Auto.joins_in_order(&tables[..2], p),
            Err(JoinOrderError::InvalidPermutation)
        ));
    }
    let plan = Auto.plan_joins(&tables[..12]).unwrap();
    assert_eq!(plan.estimated_work(), u64::MAX);
    assert_eq!(plan.order().count(), 12);
}
