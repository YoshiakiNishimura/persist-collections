//! Cross-generation and cross-file cache checks against ordinary pinned reads.
#![cfg(all(feature = "postcard", feature = "checksum"))]
use persist_collections::{
    CachePolicy, Checked, DurableBPlusTree, Postcard, ReadSession, ScanMemo,
};
use std::{fs, io};
type Format = Checked<Postcard>;
type Tree = DurableBPlusTree<u64, u64, Format>;
type Pin = ReadSession<u64, u64, Format>;
type Memo = ScanMemo<u64, u64, Format>;

fn read(pin: &Pin, memo: &mut Memo, lo: u64, hi: u64) -> io::Result<Vec<(u64, u64)>> {
    let mut out = vec![];
    pin.try_visit_range_memoized(&lo, &hi, memo, |&k, &v| {
        out.push((k, v));
        Ok(())
    })?;
    Ok(out)
}

#[test]
fn compare_pins_files_and_eviction() -> io::Result<()> {
    let mut memo = Memo::new(1 << 20);
    for offset in [10, 20] {
        let dir = tempfile::tempdir()?;
        let mut tree = Tree::open(dir.path(), 1)?;
        tree.load_sorted(0, (0..1000).map(|i| (i, i + offset)))?;
        let mut old = tree.read_session(CachePolicy::Disabled)?;
        let expected = old.range(&0, &1000)?;
        assert_eq!(read(&old, &mut memo, 0, 1000)?, expected);
        let hits = memo.hits();
        assert_eq!(read(&old, &mut memo, 0, 1000)?, expected);
        assert!(memo.hits() > hits);
        let mut batch = tree.begin_write();
        batch.remove(256);
        batch.put(257, 9999);
        batch.put(u64::MAX, 1);
        batch.commit()?;
        let mut new = tree.read_session(CachePolicy::Disabled)?;
        for (lo, hi) in [
            (2, 1),
            (0, 0),
            (255, 257),
            (257, 900),
            (1001, u64::MAX),
            (0, u64::MAX),
        ] {
            for pin in [&mut old, &mut new] {
                let expected = pin.range(&lo, &hi)?;
                assert_eq!(read(pin, &mut memo, lo, hi)?, expected);
                for cap in [0, 96] {
                    let mut small = Memo::new(cap);
                    assert_eq!(read(pin, &mut small, lo, hi)?, expected);
                    assert!(small.encoded_bytes() <= cap);
                }
            }
        }
        let mut count = 0;
        assert!(
            old.try_visit_range_memoized(&0, &1000, &mut memo, |_, _| {
                count += 1;
                Err(io::Error::other("stop"))
            })
            .is_err()
        );
        assert_eq!(count, 1);
        assert_eq!(read(&old, &mut memo, 0, 1000)?, expected);
    }
    Ok(())
}

#[test]
fn warm_leaf_still_detects_changed_or_missing_bytes() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut tree = Tree::open(dir.path(), 1)?;
    tree.load_sorted(0, [(1, 42)])?;
    let pin = tree.read_session(CachePolicy::Disabled)?;
    let mut memo = Memo::new(1024);
    assert_eq!(read(&pin, &mut memo, 0, 1)?, [(1, 42)]);
    let path = dir.path().join("pages.0");
    let original = fs::read(&path)?;
    let mut corrupted = original.clone();
    // First frame is the leaf; the file ends with a separate manifest.
    let length = u32::from_le_bytes(original[..4].try_into().unwrap()) as usize;
    corrupted[4 + length - 1] ^= 1;
    fs::write(&path, corrupted)?;
    assert!(read(&pin, &mut memo, 0, 1).is_err());
    fs::write(&path, [])?;
    assert!(read(&pin, &mut memo, 0, 1).is_err());
    fs::write(&path, original)?;
    assert_eq!(read(&pin, &mut memo, 0, 1)?, [(1, 42)]);
    assert_eq!(memo.hits(), 1);
    Ok(())
}
