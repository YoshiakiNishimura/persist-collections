use persist_collections::{
    AccessPath, AssociateKey, Auto, FullScan, HashIndex, HashLookup, Histogram, IdRecords,
    OrderedRange, PersistentBPlusTree, RecordPredicate::*, restrict,
};

#[test]
fn frequency_and_range_pick_three_different_paths() -> std::io::Result<()> {
    let mut tree = PersistentBPlusTree::new();
    for i in (0..256).rev() {
        tree.associate_key(i, "common")?;
    }
    let old = tree.clone();
    let stale = Histogram::analyze(&old);
    for i in [0, 100, u64::MAX] {
        tree.associate_key(i, "rare")?;
    }
    let index = HashIndex::build(&tree);
    let rare = TextEq("rare");
    let plan = Auto.with_statistics(&stale).explain(&index, &rare);
    assert_eq!(plan.estimated_matches, Some(0));
    assert_eq!((plan.hash_candidates, plan.hash_work), (Some(3), Some(7)));
    assert_eq!(plan.path, AccessPath::HashLookup);
    assert_eq!(
        Auto.explain(&index, &TextEq("common")).path,
        AccessPath::FullScan
    );
    assert_eq!(
        Auto.explain(&index, &IdBetween(4..=5).and(TextEq("common")))
            .path,
        AccessPath::OrderedRange
    );
    assert_eq!(Auto.explain(&tree, &rare).hash_work, None);
    assert_eq!(
        Auto.explain(&index, &IdBetween::<&str>(1..=4)).hash_work,
        None
    );
    assert_eq!(
        restrict(&index, rare.clone().using(HashLookup))
            .map(|(id, _)| id)
            .collect::<Vec<_>>(),
        [0, 100, u64::MAX]
    );
    assert_eq!(
        restrict(&HashIndex::build(&old), rare.clone().using(HashLookup)).count(),
        0
    );
    assert_eq!(restrict(&tree, rare.clone().using(HashLookup)).count(), 3);
    for p in [
        rare,
        TextEq("common"),
        TextEq("absent"),
        IdBetween(1..=110),
        IdBetween(4..=5).and(TextEq("common")),
        IdBetween(1..=110).and(TextEq("rare").and(TextEq("rare"))),
        TextEq("common").and(TextEq("rare")),
        TextEq("rare").and(IdBetween(0..=1)).and(IdBetween(5..=6)),
    ] {
        let reference = || restrict(&tree, p.clone().using(FullScan));
        assert!(reference().eq(restrict(&index, p.clone().using(HashLookup))));
        assert!(reference().eq(restrict(&index, p.clone().using(OrderedRange))));
        assert!(reference().eq(restrict(&index, p.clone().using(Auto))));
        assert!(reference().eq(restrict(
            &index,
            p.clone().using(Auto.with_statistics(&stale))
        )));
    }
    Ok(())
}

#[test]
fn empty_and_id_records() -> std::io::Result<()> {
    let mut records = IdRecords::empty();
    let p = TextEq("猫");
    assert_eq!(
        restrict(&HashIndex::build(&records), p.clone().using(HashLookup)).count(),
        0
    );
    for t in ["猫", "", "猫", "dog"] {
        records.apply(records.prepare_insert(t.into())?)?;
    }
    let index = HashIndex::build(&records);
    assert_eq!(
        restrict(&index, p.using(HashLookup))
            .map(|(id, _)| id)
            .collect::<Vec<_>>(),
        [1, 3]
    );
    assert_eq!(restrict(&index, TextEq("").using(Auto)).count(), 1);
    Ok(())
}
