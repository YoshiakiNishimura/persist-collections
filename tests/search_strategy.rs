use persist_collections::{
    AccessPath, AssociateKey, Auto, FullScan, IdRecords, OrderedRange, PersistentBPlusTree,
    RecordPredicate::*, restrict,
};

#[test]
fn same_version_same_entries() -> std::io::Result<()> {
    let mut tree = PersistentBPlusTree::new();
    let check = |tree: &PersistentBPlusTree<u64, &str>| {
        let mut exhausted = 2..=2;
        exhausted.next();
        for p in [
            TextEq("even"),
            IdBetween(0..=0),
            IdBetween(u64::MAX..=u64::MAX),
            IdBetween(11..=99)
                .and(TextEq("even"))
                .and(IdBetween(19..=101)),
            IdBetween(1..=3).and(IdBetween(5..=8)),
            IdBetween(exhausted),
            IdBetween(3..=3),
            TextEq("missing"),
        ] {
            let a = restrict(tree, p.clone().using(FullScan));
            assert!(
                restrict(tree, p.clone().using(Auto)).eq(restrict(tree, p.clone().using(FullScan)))
            );
            let b = restrict(tree, p.using(OrderedRange));
            assert!(a.eq(b));
        }
    };
    check(&tree);
    for id in (0..512).rev().filter(|i| *i != 3).chain([u64::MAX]) {
        tree.associate_key(id, if id % 2 == 0 { "even" } else { "odd" })?;
    }
    let old = tree.clone();
    tree.associate_key(0, "odd")?;
    check(&old);
    check(&tree);
    assert_eq!(
        restrict(&old, TextEq("even").using(OrderedRange))
            .next()
            .unwrap()
            .0,
        0
    );
    Ok(())
}

#[test]
fn planner_tracks_cardinality_and_bounds() -> std::io::Result<()> {
    let mut tree = PersistentBPlusTree::new();
    let narrow = IdBetween(0..=u64::MAX)
        .and(IdBetween(7..=7))
        .and(TextEq("x"));
    assert_eq!(Auto.explain(&tree, &narrow).path, AccessPath::FullScan);
    for id in 0..4 {
        tree.associate_key(id, "x")?;
    }
    let old = tree.clone();
    let tie = Auto.explain(&tree, &narrow);
    assert_eq!(tie.range_work, Some(tie.scan_work));
    assert_eq!(tie.path, AccessPath::FullScan);
    for id in 4..64 {
        tree.associate_key(id, "x")?;
    }
    assert_eq!(Auto.explain(&old, &narrow), tie);
    let plan = Auto.explain(&tree, &narrow);
    assert_eq!(plan.path, AccessPath::OrderedRange);
    assert_eq!(
        (plan.entries, plan.candidate_upper_bound, plan.range_work),
        (64, 1, Some(8))
    );
    assert_eq!(
        restrict(&tree, narrow.using(Auto)).collect::<Vec<_>>(),
        [(7, &"x")]
    );
    let wide = Auto.explain(&tree, &TextEq("x"));
    assert_eq!(wide.path, AccessPath::FullScan);
    assert_eq!(wide.candidate_upper_bound, 64);
    let empty = IdBetween::<&str>(0..=2).and(IdBetween(3..=4));
    assert_eq!(Auto.explain(&tree, &empty).candidate_upper_bound, 0);
    assert_eq!(restrict(&tree, empty.using(Auto)).count(), 0);
    Ok(())
}

#[test]
fn slice_cost_accounts_for_two_seeks() -> std::io::Result<()> {
    let mut records = IdRecords::empty();
    for _ in 0..64 {
        records.apply(records.prepare_insert("x".into())?)?;
    }
    let p = IdBetween::<&str>(1..=2);
    let plan = Auto.explain(&records, &p);
    assert_eq!(plan.range_work, Some(14));
    assert_eq!(plan.path, AccessPath::OrderedRange);
    assert!(
        restrict(&records, p.clone().using(Auto))
            .map(|(id, r)| (id, r.text()))
            .eq(restrict(&records, p).map(|(id, r)| (id, r.text())))
    );
    Ok(())
}
