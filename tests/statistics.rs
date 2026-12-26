use persist_collections::{
    AccessPath, AssociateKey, Auto, Estimate, FullScan, Histogram, PersistentBPlusTree,
    RecordPredicate::{self, *},
    Statistics, restrict,
};

#[test]
fn stale_zero_does_not_hide_new_rows() -> std::io::Result<()> {
    let mut tree = PersistentBPlusTree::new();
    let empty = Histogram::analyze(&tree);
    for i in 0..64 {
        tree.associate_key(i, "old")?;
    }
    let old = Histogram::analyze(&tree);
    for i in 1000..1128 {
        tree.associate_key(i, if i % 2 == 0 { "new" } else { "old" })?;
    }
    let fresh = Histogram::analyze(&tree);
    let p = IdBetween(1000..=2000).and(TextEq("new"));
    let stale = Auto.with_statistics(&old).explain(&tree, &p);
    assert_eq!(
        (stale.estimated_candidates, stale.estimated_matches),
        (0, Some(0))
    );
    assert_eq!(stale.path, AccessPath::OrderedRange);
    let now = Auto.with_statistics(&fresh).explain(&tree, &p);
    assert_eq!(now.path, AccessPath::FullScan);
    assert_eq!(
        Auto.with_statistics(&empty).explain(&tree, &p),
        Auto.explain(&tree, &p)
    );
    for stats in [&empty, &old, &fresh] {
        let rows = restrict(&tree, p.clone().using(Auto.with_statistics(stats)));
        assert!(rows.eq(restrict(&tree, p.clone().using(FullScan))));
    }
    assert_eq!(
        restrict(&tree, p.using(Auto.with_statistics(&old))).count(),
        64
    );
    Ok(())
}

#[test]
fn sparse_keys_and_correlated_text() -> std::io::Result<()> {
    let mut tree = PersistentBPlusTree::new();
    for i in 0..128 {
        tree.associate_key(i * 1000, if i < 64 { "a" } else { "b" })?;
    }
    let h = Histogram::analyze(&tree);
    let p = IdBetween(0..=3000).and(TextEq("a")).and(TextEq("a"));
    assert_eq!(Auto.explain(&tree, &p).path, AccessPath::FullScan);
    let plan = Auto.with_statistics(&h).explain(&tree, &p);
    assert_eq!(plan.path, AccessPath::OrderedRange);
    assert_eq!(
        (plan.estimated_candidates, plan.estimated_matches),
        (4, Some(4))
    );
    assert_eq!(h.estimate(&p.and(TextEq("b")), 128).unwrap().matches, 0);
    assert_eq!(
        h.estimate(&TextEq("b"), 256),
        Some(Estimate {
            candidates: 256,
            matches: 128
        })
    );
    assert_eq!(
        h.estimate(&IdBetween::<&str>(0..=500), 128)
            .unwrap()
            .candidates,
        1
    );
    assert_eq!(
        h.estimate(
            &TextEq("a").and(IdBetween(1..=3)).and(IdBetween(4..=7)),
            128
        )
        .unwrap()
        .candidates,
        0
    );
    Ok(())
}

#[test]
fn custom_estimates_are_clamped() -> std::io::Result<()> {
    struct Extreme;
    impl Statistics<&str> for Extreme {
        fn estimate(&self, _: &RecordPredicate<&str>, _: u64) -> Option<Estimate> {
            Some(Estimate {
                candidates: u64::MAX,
                matches: u64::MAX,
            })
        }
    }
    let mut tree = PersistentBPlusTree::new();
    for i in [0, 1, u64::MAX] {
        tree.associate_key(i, "a")?;
    }
    let h = Histogram::analyze(&tree);
    let p = IdBetween(u64::MAX..=u64::MAX).and(TextEq("a"));
    let plan = Auto.with_statistics(&Extreme).explain(&tree, &p);
    assert_eq!(
        (plan.estimated_candidates, plan.estimated_matches),
        (1, Some(1))
    );
    assert_eq!(h.estimate(&p, 3).unwrap().matches, 1);
    assert_eq!(
        h.estimate(&TextEq("a"), u64::MAX).unwrap().matches,
        u64::MAX
    );
    Ok(())
}

#[test]
fn frequencies_keep_heavy_hitters_and_group_the_tail() -> std::io::Result<()> {
    let mut tree = PersistentBPlusTree::new();
    for i in 0..2048 {
        tree.associate_key(
            i,
            if i % 32 < 12 {
                "hot".to_owned()
            } else {
                i.to_string()
            },
        )?;
    }
    let h = Histogram::analyze(&tree);
    assert_eq!(h.estimate(&TextEq("hot"), 2048).unwrap().matches, 64 * 12);
    assert_eq!(h.estimate(&TextEq("unseen"), 2048).unwrap().matches, 64);
    Ok(())
}
