use persist_collections::{
    ApplyBatch, ArrayChange, Auto, Collection, IdChange, IdRecords, Incremental, MapChange,
    PersistentBPlusTree, PushBack, RemoveAt, ReplaceAt, VecChange, apply,
    logical::typed::{
        laws::{Identity, Scale, Then, Utf8Bytes, WrappingSum},
        scan,
    },
};
use std::io;

#[test]
fn id_changes_failures_and_rebuild() -> io::Result<()> {
    let mut data = Incremental::new(IdRecords::empty(), Then(Utf8Bytes, Scale(2)))?;
    let id = data.insert("茶".into())?;
    let c = data.source().prepare_insert("🦀".into())?;
    apply(&mut data, c)?;
    data.insert("茶".into())?;
    assert_eq!(data.total(), 20);
    data.delete(id)?;
    assert_eq!(data.total(), 14);
    assert_eq!(data.delete(id).unwrap_err().kind(), io::ErrorKind::NotFound);
    assert!(
        data.apply(IdChange::Insert {
            id,
            text: "stale".into(),
            next_id: id + 1
        })
        .is_err()
    );
    assert_eq!(data.total(), 14);
    assert_eq!(data.source().next_id(), 4);
    let q = scan(&data)
        .map(|(_, r)| r.text().to_owned())
        .map_with(Then(Utf8Bytes, Scale(2)))
        .reduce_with(WrappingSum);
    assert_eq!(Auto.optimize(&q).execute(), [data.total()]);
    drop(q);
    let mut restored = Incremental::new(data.into_inner(), Then(Utf8Bytes, Scale(2)))?;
    assert_eq!(restored.total(), 14);
    restored.apply(IdChange::Delete { id: 2 })?;
    restored.delete(3)?;
    assert_eq!(restored.total(), 0);
    Ok(())
}

#[test]
fn tree_overwrites_and_removes_match_full_scan() -> io::Result<()> {
    let mut view = Incremental::new(PersistentBPlusTree::<u64, u64>::new(), Scale(7))?;
    let mut reference = std::collections::BTreeMap::new();
    for i in 0u64..1500 {
        let key = (i * 47) % 97;
        let value = u64::MAX - i;
        match i % 4 {
            0 => {
                view.delete(key)?;
                reference.remove(&key);
            }
            1 => {
                view.insert(key, value)?;
                reference.insert(key, value);
            }
            2 => {
                apply(&mut view, MapChange::Associate { key, value })?;
                reference.insert(key, value);
            }
            _ => {
                view.apply(MapChange::Remove { key })?;
                reference.remove(&key);
            }
        }
        assert_eq!(
            view.total(),
            reference
                .values()
                .copied()
                .fold(0u64, u64::wrapping_add)
                .wrapping_mul(7)
        );
        assert!(view.entries().eq(reference.iter().map(|(&k, v)| (k, v))));
    }
    Ok(())
}

#[test]
fn positions_and_atomic_batch() -> io::Result<()> {
    let mut v = Incremental::new(vec![u64::MAX, 2, 2], Scale(3))?;
    assert_eq!(v.total(), 9);
    v.insert(1, 9)?;
    apply(&mut v, RemoveAt { at: 2 })?;
    apply(&mut v, PushBack(3))?;
    assert_eq!(v.total(), 39);
    assert!(
        apply(
            &mut v,
            ApplyBatch(vec![VecChange::Push(5), VecChange::Remove { at: 99 }])
        )
        .is_err()
    );
    assert!(v.insert(99, 4).is_err());
    assert_eq!(v.total(), 39);
    assert_eq!(v.source(), &[u64::MAX, 9, 2, 3]);
    apply(
        &mut v,
        ApplyBatch(vec![
            VecChange::Replace { at: 0, value: 2 },
            VecChange::Remove { at: 1 },
        ]),
    )?;
    assert_eq!(v.total(), 21);
    let mut a = Incremental::new([1u64, 4], Scale(2))?;
    apply(&mut a, ReplaceAt { at: 0, value: 5 })?;
    assert!(a.apply(ArrayChange::Replace { at: 2, value: 999 }).is_err());
    assert_eq!(a.total(), 18);
    assert!(Incremental::new(vec![1u64], Identity).is_err());
    Ok(())
}
