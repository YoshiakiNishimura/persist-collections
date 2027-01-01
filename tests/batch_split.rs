//! Compare layouts including snapshots held across repeated left-edge splits.
#![cfg(feature = "postcard")]
use persist_collections::{BatchSplit, CachePolicy, DurableBPlusTree, Postcard};
use std::{collections::BTreeMap, io, num::NonZeroUsize};
type Tree = DurableBPlusTree<u64, u64, Postcard>;

fn exercise(split: BatchSplit, budget: Option<NonZeroUsize>) -> io::Result<u64> {
    let tmp = tempfile::tempdir()?;
    let mut db = Tree::open(tmp.path(), 1)?;
    if let Some(bytes) = budget {
        db = db.with_leaf_budget(bytes);
    }
    let mut model = BTreeMap::new();
    let mut batch = db.begin_write();
    for key in 100..=356 {
        batch.put(key, key);
        model.insert(key, key);
    }
    batch.commit_with_split(split)?;
    let mut pin = db.read_session(CachePolicy::Disabled)?;
    let old = pin.range(&0, &u64::MAX)?;
    for key in (0..100).rev() {
        let mut batch = db.begin_write();
        batch.put(key, key);
        batch.put(key, key + 1);
        model.insert(key, key + 1);
        batch.commit_with_split(split)?;
        assert_eq!(
            db.range(&0, &u64::MAX)?,
            model.iter().map(|(&k, &v)| (k, v)).collect::<Vec<_>>()
        );
    }
    let size = std::fs::metadata(tmp.path().join("pages.0"))?.len();
    let mut batch = db.begin_write();
    for key in 0..350 {
        batch.remove(key);
        model.remove(&key);
    }
    batch.put(u64::MAX, 0);
    model.insert(u64::MAX, 0);
    batch.commit_with_split(split)?;
    assert_eq!(pin.range(&0, &u64::MAX)?, old);
    drop(pin);
    drop(db);
    let db = Tree::open(tmp.path(), 1)?;
    assert_eq!(
        db.range(&0, &u64::MAX)?,
        model.into_iter().collect::<Vec<_>>()
    );
    Ok(size)
}

#[test]
fn balanced_reduces_repeated_left_edge_growth() -> io::Result<()> {
    assert!(exercise(BatchSplit::Balanced, None)? < exercise(BatchSplit::Packed, None)?);
    exercise(BatchSplit::Balanced, NonZeroUsize::new(22))?;
    Ok(())
}
