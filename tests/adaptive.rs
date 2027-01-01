use persist_collections::{
    AccessPath, Auto, FullScan, IdRecords, JoinStrategy, JoinTable, Maintenance,
    RecordPredicate as P,
    adaptive::{Choice, Controller},
    restrict,
};

#[test]
fn failure_and_loss_of_capability() {
    let mut c = Controller::new(0);
    let choose = |x, _| Choice {
        best: x,
        incumbent_valid: true,
        payload: (),
    };
    c.step(
        || Some(2),
        |x| x + 1,
        choose,
        |p, ()| {
            assert_eq!(p, 0);
            Ok::<_, ()>(())
        },
    )
    .unwrap();
    assert_eq!(c.pending(), Some(3));
    assert!(c.step(|| Some(3), |x| x, choose, |_, ()| Err(())).is_err());
    assert_eq!((c.active(), c.pending(), c.switches()), (0, Some(3), 0));
    c.step(
        || Some(1),
        |x| x,
        |best, _| Choice {
            best,
            incumbent_valid: false,
            payload: (),
        },
        |_, ()| Ok::<_, ()>(()),
    )
    .unwrap();
    assert_eq!((c.active(), c.pending(), c.switches()), (1, None, 1));
}

#[test]
fn index_and_search() -> std::io::Result<()> {
    let mut db = Auto.adaptive_index(IdRecords::empty(), 8.try_into().unwrap());
    for i in 0..16 {
        db.insert(i.to_string())?;
    }
    assert_eq!(db.controller().active(), Maintenance::Deferred);
    for _ in 0..3 {
        assert_eq!(db.restrict(P::TextEq("5")).len(), 1);
    }
    assert_eq!(db.search().active(), AccessPath::HashLookup);
    let id = db.insert("5".into())?;
    assert_eq!(db.data().pending_count(), 1);
    assert_eq!(db.restrict(P::TextEq("5")).len(), 2);
    assert_ne!(db.search().active(), AccessPath::HashLookup);
    db.delete(id)?;
    for _ in 0..24 {
        let p = P::TextEq("5");
        let expected: Vec<_> = restrict(db.data().source(), p.clone().using(FullScan))
            .map(|(id, _)| id)
            .collect();
        assert_eq!(
            db.restrict(p)
                .into_iter()
                .map(|(id, _)| id)
                .collect::<Vec<_>>(),
            expected
        );
    }
    assert_eq!(db.controller().active(), Maintenance::Immediate);
    assert_eq!(db.data().pending_count(), 0);
    assert_eq!(db.search().active(), AccessPath::HashLookup);
    let mut stream = Auto.adaptive_search();
    for _ in 0..3 {
        assert_eq!(
            restrict(db.data(), P::<&str>::IdBetween(3..=4).using(&mut stream)).count(),
            2
        );
    }
    assert_eq!(stream.controller().active(), AccessPath::OrderedRange);
    Ok(())
}

#[test]
fn join_rechecks_order_and_index() {
    let right: Vec<_> = (0..128).map(|i| i / 2).collect();
    let plain = JoinTable::new(right.clone(), |x| *x);
    let indexed = JoinTable::new(right.clone(), |x| *x).with_index();
    let mut stream = Auto.adaptive_join();
    let mut run = |table: &JoinTable<i32, i32>, xs: Vec<i32>| {
        let plan = table.plan_adaptive(xs.clone(), |x| *x, &mut stream);
        let expected = table.plan(xs, |x| *x, JoinStrategy::NestedLoop).unwrap();
        assert!(plan.iter().eq(expected.iter()));
        plan.strategy()
    };
    for _ in 0..3 {
        run(&plain, right.clone());
    }
    assert_eq!(run(&plain, right.clone()), JoinStrategy::Merge);
    let reversed = right.iter().rev().copied().collect::<Vec<_>>();
    assert_ne!(run(&plain, reversed.clone()), JoinStrategy::Merge);
    for _ in 0..3 {
        run(&plain, reversed.clone());
    }
    assert_eq!(run(&plain, reversed), JoinStrategy::Hash);
    for _ in 0..3 {
        run(&indexed, vec![3, 2]);
    }
    assert_eq!(run(&indexed, vec![3, 2]), JoinStrategy::Index);
    assert_ne!(run(&plain, vec![3, 2]), JoinStrategy::Index);
}

#[test]
fn rebuild_small_mixed_index() -> std::io::Result<()> {
    let mut db = Auto.adaptive_index(IdRecords::empty(), 2.try_into().unwrap());
    for i in 0..2 {
        db.insert(i.to_string())?;
        assert_eq!(db.restrict(P::TextEq("0")).len(), 1);
    }
    assert_eq!(db.controller().active(), Maintenance::Rebuild);
    let id = db.insert("0".into())?;
    assert_eq!(db.restrict(P::TextEq("0")).len(), 2);
    db.delete(id)?;
    assert_eq!(db.restrict(P::TextEq("0")).len(), 1);
    Ok(())
}
