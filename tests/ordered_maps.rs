use persist_collections::{
    All, Associate, AssociateKey, Collection, FiniteOrderedMap, One, OrderedAddresses,
    PersistentBPlusTree, PersistentBufferedTree, PersistentPaCTree, PersistentPackedMemoryMap,
    PersistentRedBlackTree, PersistentZipZipTree, RemoveByKey, RemoveKey, apply, restrict,
};
use std::collections::BTreeMap;

fn check_laws<M>()
where
    M: FiniteOrderedMap<i32, i32>
        + Collection<Address = i32, Item = i32>
        + OrderedAddresses
        + AssociateKey
        + RemoveKey,
{
    assert_eq!(
        <M as persist_collections::CollectionShape>::SHAPE.order,
        persist_collections::IterationOrder::AscendingKey
    );
    let empty = M::default();
    assert!(
        persist_collections::logical::typed::scan(&empty)
            .execute_ordered()
            .as_slice()
            .is_empty()
    );
    let mut map = empty.clone();
    let mut expected = BTreeMap::new();
    for index in 0..2_000_i32 {
        let key = (index * 173) % 1291;
        apply(&mut map, Associate { key, value: index }).unwrap();
        expected.insert(key, index);
    }
    let before_deletion = map.clone();
    for key in (0..1291).step_by(7) {
        apply(&mut map, RemoveByKey(key)).unwrap();
        expected.remove(&key);
    }
    let ordered = persist_collections::logical::typed::scan(&map).execute_ordered();
    let part = persist_collections::logical::typed::range(&map, 100..300).execute_ordered();
    assert!(
        ordered
            .as_slice()
            .iter()
            .map(|(k, v)| (*k, **v))
            .eq(expected.iter().map(|(k, v)| (*k, *v)))
    );
    assert!(
        part.as_slice()
            .iter()
            .map(|(k, v)| (*k, **v))
            .eq(expected.range(100..300).map(|(k, v)| (*k, *v)))
    );
    assert!(restrict(&empty, All).next().is_none());
    assert_eq!(restrict(&map, All).count(), expected.len());
    assert_eq!(
        restrict(&map, All)
            .map(|(key, value)| (key, *value))
            .collect::<Vec<_>>(),
        expected.into_iter().collect::<Vec<_>>()
    );
    assert_eq!(restrict(&before_deletion, One(0)).next(), Some((0, &1291)));
}

#[test]
fn all_representations_obey_the_same_finite_map_laws() {
    check_laws::<PersistentBPlusTree<i32, i32>>();
    check_laws::<PersistentBufferedTree<i32, i32>>();
    check_laws::<PersistentPaCTree<i32, i32>>();
    check_laws::<PersistentPackedMemoryMap<i32, i32>>();
    check_laws::<PersistentRedBlackTree<i32, i32>>();
    check_laws::<PersistentZipZipTree<i32, i32>>();
}

#[test]
fn persistent_maps_accept_non_copy_keys_through_the_common_operations() {
    let original = PersistentBPlusTree::<String, i32>::new();
    let mut changed = original.clone();
    apply(
        &mut changed,
        Associate {
            key: "beta".to_owned(),
            value: 2,
        },
    )
    .unwrap();
    apply(
        &mut changed,
        Associate {
            key: "alpha".to_owned(),
            value: 1,
        },
    )
    .unwrap();

    assert!(
        restrict(&original, One("alpha".to_owned()))
            .next()
            .is_none()
    );
    assert_eq!(
        restrict(&changed, One("alpha".to_owned())).next(),
        Some(("alpha".to_owned(), &1))
    );
}
