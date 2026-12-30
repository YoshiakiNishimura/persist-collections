#![cfg(feature = "postcard")]
use persist_collections::{DurableBPlusTree, Postcard, concurrency::*};
use std::{io, mem::size_of, sync::Mutex};
type Tree = DurableBPlusTree<u64, u64, Postcard>;

fn exercise(c: &mut impl ConcurrencyContract<u64, u64>) -> io::Result<()> {
    assert_eq!(c.read(&9)?, None);
    c.update(9, |v| {
        assert_eq!(v, None);
        Some(2)
    })?;
    c.update(9, |v| v.map(|n| n + 1))?;
    c.update(9, |v| {
        assert_eq!(v, Some(3));
        None
    })?;
    assert_eq!(c.read(&9)?, None);
    c.update(7, |v| Some(v.unwrap_or(0) + 1))?;
    Ok(())
}
#[test]
fn contracts_persist_the_same_edits() -> io::Result<()> {
    const {
        assert!(size_of::<SingleOwner<Tree>>() == size_of::<Tree>());
        assert!(size_of::<ExternalExclusive<'_, Tree>>() == size_of::<&mut Tree>());
    }
    for mode in 0..4 {
        let dir = tempfile::tempdir()?;
        let db = Tree::open(dir.path(), 1)?;
        match mode {
            0 => exercise(&mut SingleOwner(db))?,
            1 => {
                let lock = Mutex::new(db);
                let mut guard = lock.lock().unwrap();
                exercise(&mut ExternalExclusive::new(&mut *guard))?;
            }
            2 => exercise(&mut &InternalLock::new(db))?,
            _ => exercise(&mut Mvcc(db))?,
        }
        let reopened = Tree::open(dir.path(), 1)?;
        assert_eq!(reopened.get(&7)?, Some(1));
        assert_eq!(reopened.get(&9)?, None);
    }
    Ok(())
}

#[test]
fn stale_owner_cannot_overwrite_an_independent_handle() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let open = || Tree::open(dir.path(), 1);
    let mut a = SingleOwner(open()?);
    let mut b = SingleOwner(open()?);
    // Inject a publication after the read, before certification.
    let error = a
        .update(3, |_| {
            b.update(3, |_| Some(7)).unwrap();
            Some(9)
        })
        .unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::WouldBlock);
    assert_eq!(open()?.get(&3)?, Some(7));
    Ok(())
}

#[test]
fn mvcc_accepts_disjoint_but_rejects_same_key() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let open = || Tree::open(dir.path(), 1);
    let mut a = Mvcc(open()?);
    let mut b = Mvcc(open()?);
    a.update(1, |_| {
        b.update(2, |_| Some(7)).unwrap();
        Some(9)
    })?;
    assert_eq!(a.read(&2)?, Some(7));
    let error = a
        .update(1, |v| {
            b.update(1, |_| None).unwrap();
            v
        })
        .unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::WouldBlock);
    assert_eq!(open()?.get(&1)?, None);
    assert_eq!(open()?.get(&2)?, Some(7));
    Ok(())
}
