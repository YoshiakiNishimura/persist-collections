use persist_collections::{
    AssociateKey, FullScan, OrderedRange, PersistentBPlusTree, RecordPredicate::*, restrict,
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
