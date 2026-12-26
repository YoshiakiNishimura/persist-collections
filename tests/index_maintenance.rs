use persist_collections::{
    Auto, FullScan, HashLookup, IdChange, IdRecords, Maintained,
    Maintenance::{self, *},
    MapChange, OrderedRange, PersistentBPlusTree, QueryStats,
    RecordPredicate::*,
    RemoveByKey, Statistics, apply, restrict,
};

type Tree = PersistentBPlusTree<u64, &'static str>;

fn check(m: &Maintained<Tree>) {
    for p in [
        TextEq("a"),
        TextEq("b"),
        TextEq("c"),
        TextEq("absent"),
        IdBetween(1..=10),
        IdBetween(2..=15).and(TextEq("a")),
        TextEq("a").and(TextEq("b")),
    ] {
        let expected = || restrict(m.source(), p.clone().using(FullScan));
        assert!(expected().eq(restrict(m, p.clone().using(Auto))));
        assert!(expected().eq(restrict(m, p.clone().using(HashLookup))));
        assert!(expected().eq(restrict(m, p.clone().using(OrderedRange))));
        let plan = Auto.explain(m, &p);
        if m.pending_count() == 0 {
            assert_eq!(plan.estimated_matches, Some(expected().count() as u64));
            assert_eq!(
                plan.estimated_candidates,
                restrict(m.source(), IdBetween::<&str>(p.id_bounds()).using(FullScan)).count()
                    as u64
            );
        } else {
            assert_eq!(plan.hash_candidates, None);
            assert_eq!(plan.estimated_matches, None);
        }
    }
    if m.pending_count() == 0 {
        for text in ["a", "b", "c", "absent"] {
            let ids = restrict(m.source(), TextEq(text).using(FullScan))
                .map(|(i, _)| i)
                .collect::<Vec<_>>();
            assert_eq!(m.posting_ids(text), Some(ids.as_slice()));
        }
    }
}

#[test]
fn mixed_history() -> std::io::Result<()> {
    for policy in [Immediate, Deferred, Rebuild] {
        let mut m = Maintained::new(Tree::new(), policy);
        for i in 0..80 {
            let key = if i == 0 { u64::MAX } else { i * 13 % 23 };
            match i % 5 {
                0 => m.insert(key, "a")?,
                1 => apply(&mut m, MapChange::Associate { key, value: "b" })?,
                2 => m.insert(key, "c")?,
                3 => m.delete(key)?,
                _ => apply(&mut m, RemoveByKey(key))?,
            }
            check(&m);
            if i % 13 == 0 {
                m.flush();
                check(&m);
            }
        }
        m.rebuild();
        check(&m);
    }
    Ok(())
}

#[test]
fn deferred_replacements_and_policy_switch() -> std::io::Result<()> {
    let mut m = Maintained::new(Tree::new(), Immediate);
    m.insert(4, "a")?;
    m.set_policy(Deferred);
    m.insert(4, "b")?;
    m.delete(4)?;
    m.insert(4, "c")?;
    m.insert(7, "a")?;
    m.delete(7)?;
    assert_eq!(m.pending_count(), 2);
    check(&m);
    m.set_policy(Rebuild);
    assert_eq!(m.pending_count(), 0);
    check(&m);
    m.delete(4)?;
    check(&m);
    Ok(())
}

#[test]
fn record_failures_leave_maintenance_unchanged() -> std::io::Result<()> {
    for mode in [Maintenance::Immediate, Deferred, Rebuild] {
        let mut m = Maintained::new(IdRecords::empty(), mode);
        let id = m.insert("a".into())?;
        let op = m.source().prepare_insert("b".into())?;
        apply(&mut m, op)?;
        m.delete(id)?;
        let pending = m.pending_count();
        assert!(m.delete(id).is_err());
        assert!(
            apply(
                &mut m,
                IdChange::Insert {
                    id: 1,
                    next_id: 2,
                    text: "wrong".into()
                }
            )
            .is_err()
        );
        assert_eq!(m.pending_count(), pending);
        assert_eq!(
            restrict(&m, TextEq("b").using(HashLookup))
                .next()
                .unwrap()
                .0,
            2
        );
        m.flush();
        assert_eq!(m.estimate(&TextEq("b"), 1).unwrap().matches, 1);
        assert_eq!(m.posting_ids("a"), Some(&[][..]));
        assert_eq!(m.posting_ids("b"), Some(&[2][..]));
    }
    Ok(())
}

#[test]
fn optimizer_uses_only_live_frequencies() -> std::io::Result<()> {
    let mut tree = Tree::new();
    for i in 0..128 {
        persist_collections::AssociateKey::associate_key(&mut tree, i, "a")?;
    }
    let mut m = Maintained::new(tree, Deferred);
    let rare = TextEq("rare");
    assert_eq!(Auto.explain(&m, &rare).hash_candidates, Some(0));
    m.insert(77, "rare")?;
    assert_eq!(Auto.explain(&m, &rare).hash_candidates, None);
    assert_eq!(restrict(&m, rare.clone().using(Auto)).count(), 1);
    m.flush();
    let plan = Auto.explain(&m, &rare);
    assert_eq!(plan.path, persist_collections::AccessPath::HashLookup);
    assert_eq!(plan.hash_candidates, Some(1));
    assert_eq!(restrict(&m, rare.using(Auto)).next().unwrap().0, 77);
    Ok(())
}
