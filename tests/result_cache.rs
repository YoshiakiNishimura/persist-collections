#![cfg(feature = "postcard")]
use persist_collections::{
    CachePolicy, DurableBPlusTree, Postcard,
    result_cache::{
        Group,
        Plan::{self, *},
        Replacement::*,
    },
};
use std::{io, time::Duration};
type Tree = DurableBPlusTree<u64, u64, Postcard>;
#[test]
fn versions_absence_and_parallel_churn() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 1)?;
    db.load_sorted(0, (0..64).map(|k| (k, k + 1)))?;
    let g = Group::parallel(&db, CachePolicy::Disabled, 2.try_into().unwrap(), 3)?;
    let mut a = g.reader(Shared(Fifo), 0);
    let mut b = g.reader(Shared(Lru), 0);
    assert_eq!(a.get(&99)?, None);
    assert_eq!(b.get(&99)?, None);
    assert_eq!(b.sample().hits, 1);
    let mut tx = db.begin_write();
    tx.put(99, 42);
    tx.put(1, 88);
    tx.commit()?;
    let new = Group::new(db.read_session(CachePolicy::Disabled)?, 3);
    assert_eq!(new.reader(Shared(Fifo), 0).get(&99)?, Some(42));
    assert_eq!(a.get(&99)?, None);
    std::thread::scope(|s| {
        for i in 0..4 {
            let mut r = g.reader_on(i, Bypass, 2);
            let group = &g;
            s.spawn(move || {
                for n in 0..1200 {
                    if n % 13 == 0 {
                        r.switch(
                            [Local(Fifo), Shared(Lru), Bypass, Shared(Fifo), Local(Lru)]
                                [(n + i) % 5],
                        );
                    }
                    if n % 37 == 0 {
                        group.clear_shared().unwrap();
                    }
                    let k = ((n * 17 + i) % 101) as u64;
                    assert_eq!(r.get(&k).unwrap(), (k < 64).then_some(k + 1));
                }
            });
        }
    });
    Ok(())
}
#[test]
fn eviction_and_controller() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 1)?;
    db.load_sorted(0, (0..4).map(|k| (k, k)))?;
    let g = Group::new(db.read_session(CachePolicy::Disabled)?, 2);
    for (policy, hits) in [(Fifo, 1), (Lru, 2)] {
        let mut r = g.reader(Local(policy), 2);
        for k in [1, 2, 1, 3, 1] {
            assert_eq!(r.get(&k)?, Some(k));
        }
        assert_eq!(r.sample().hits, hits);
        assert!(r.sample().evictions > 0);
    }
    let mut r = g.reader(Bypass, 2);
    for _ in 0..8 {
        assert_eq!(r.get(&1)?, Some(1));
        let ns = if r.plan() == Shared(Fifo) { 1 } else { 100 };
        r.adapt_latency(Duration::from_nanos(ns), 5);
    }
    assert_eq!(r.plan(), Shared(Fifo));
    let mut off = g.reader(Plan::Bypass, 0);
    assert_eq!(off.adapt_latency(Duration::ZERO, 0), Bypass);
    Ok(())
}

#[test]
fn binary_and_owned_reads_share_one_pinned_value() -> io::Result<()> {
    use persist_collections::BinaryValue;
    let dir = tempfile::tempdir()?;
    let mut tree = DurableBPlusTree::<u64, BinaryValue, Postcard>::open(dir.path(), 17)?;
    tree.load_sorted(
        0,
        (0..512).map(|k| (k * 2, BinaryValue(vec![k as u8; 1024]))),
    )?;
    let unit = std::num::NonZeroU64::new(4096).unwrap();
    for policy in [
        CachePolicy::Disabled,
        CachePolicy::Branches {
            pages: 16,
            bytes: 65536,
        },
        CachePolicy::All {
            pages: 16,
            bytes: 65536,
        },
    ] {
        let group = Group::new(tree.read_session(policy)?, 2);
        let mut a = group.reader(Shared(Lru), 2);
        let mut b = group.reader(Shared(Fifo), 2);
        let want = Some(BinaryValue(vec![8; 1024]));
        let mut v = a.get_binary(&16, unit)?.unwrap();
        v.0.clear();
        assert_eq!(b.get(&16)?, want);
        assert_eq!(b.get(&17)?, None);
        assert_eq!(a.get_binary(&17, unit)?, None);
        assert_eq!(a.sample().hits, 1);
        assert_eq!(b.sample().hits, 1);
        for plan in [Local(Fifo), Local(Lru), Bypass, Shared(Lru)] {
            a.switch(plan);
            for k in [16, 17, 20, 1024, 18, 16] {
                assert_eq!(a.get_binary(&k, unit)?, b.get(&k)?);
            }
        }
    }
    let old = Group::new(tree.read_session(CachePolicy::Disabled)?, 2);
    let mut r = old.reader(Shared(Lru), 0);
    assert_eq!(r.get_binary(&17, unit)?, None);
    let mut tx = tree.begin_write();
    tx.put(17, BinaryValue(vec![5; 4097]));
    tx.commit()?;
    assert_eq!(r.get(&17)?, None);
    let new = Group::new(tree.read_session(CachePolicy::Disabled)?, 2);
    assert_eq!(
        new.reader(Shared(Lru), 0).get_binary(&17, unit)?,
        Some(BinaryValue(vec![5; 4097]))
    );
    Ok(())
}

#[test]
fn locality_windows_choose_without_changing_pinned_answers() -> io::Result<()> {
    use persist_collections::{BinaryValue, result_cache::Locality};
    let dir = tempfile::tempdir()?;
    let mut tree = DurableBPlusTree::<u64, BinaryValue, Postcard>::open(dir.path(), 17)?;
    tree.load_sorted(
        0,
        (0..256).map(|k| (2 * k, BinaryValue(vec![k as u8; 256]))),
    )?;
    for policy in [
        CachePolicy::Disabled,
        CachePolicy::Branches {
            pages: 8,
            bytes: 65536,
        },
        CachePolicy::All {
            pages: 256,
            bytes: 65536,
        },
    ] {
        let group = Group::new(tree.read_session(policy)?, 0);
        let mut r = group.reader(Bypass, 8);
        let unit = std::num::NonZeroU64::new(4096).unwrap();
        for (slots, expected) in [
            (0, Bypass),
            (0, Local(Fifo)),
            (usize::MAX, Local(Fifo)),
            (usize::MAX, Bypass),
        ] {
            let mut window = Locality::default();
            for k in [2, 52, 256, 3, 2, 3, 52, 256] {
                let want = (k % 2 == 0).then(|| BinaryValue(vec![(k / 2) as u8; 256]));
                assert_eq!(r.sample_binary(&k, unit, &mut window)?, want);
            }
            assert!(window.prefers_values(0, 8));
            assert!(!window.prefers_values(usize::MAX, 8));
            assert_eq!(r.adapt_locality(window, slots, Fifo), expected);
            assert_eq!(r.get_binary(&2, unit)?, Some(BinaryValue(vec![1; 256])));
            assert_eq!(r.get_binary(&3, unit)?, None);
        }
    }
    Ok(())
}

#[cfg(target_os = "linux")]
#[test]
fn handoff_releases_once_after_confirmation() -> io::Result<()> {
    use persist_collections::{
        AccessPattern, BinaryValue,
        result_cache::{Locality, PageHandoff, PayloadBudget},
    };
    use std::sync::atomic::{AtomicUsize, Ordering};
    static RELEASES: AtomicUsize = AtomicUsize::new(0);
    let budget = PayloadBudget {
        available: 1024,
        reserve: 511,
        bytes_per_entry: 256.try_into().unwrap(),
    };
    assert_eq!(budget.entries(), 2);
    assert_eq!(
        PayloadBudget {
            reserve: usize::MAX,
            ..budget
        }
        .entries(),
        0
    );
    let dir = tempfile::tempdir()?;
    let mut tree = DurableBPlusTree::<u64, BinaryValue, Postcard>::open(dir.path(), 17)?;
    tree.load_sorted(0, (0..8).map(|k| (k, BinaryValue(vec![k as u8; 256]))))?;
    let group = Group::new(tree.read_session(CachePolicy::Disabled)?, 0);
    let mut r = group.reader(Bypass, budget.entries());
    let unit = 4096.try_into().unwrap();
    let policy = PageHandoff {
        release: Some(|| {
            RELEASES.fetch_add(1, Ordering::Relaxed);
        }),
        bypass_access: AccessPattern::Normal,
        cached_access: AccessPattern::Random,
    };
    for cycle in 0..3 {
        for (slots, expected) in [
            (0, Bypass),
            (0, Local(Fifo)),
            (usize::MAX, Local(Fifo)),
            (usize::MAX, Bypass),
        ] {
            let mut sample = Locality::default();
            for _ in 0..2 {
                r.sample_binary(&1, unit, &mut sample)?;
            }
            let (plan, hint) = r.adapt_pages(sample, slots, Fifo, &policy);
            hint?;
            assert_eq!(plan, expected);
            assert_eq!(r.get_binary(&1, unit)?, Some(BinaryValue(vec![1; 256])));
            assert_eq!(r.get_binary(&99, unit)?, None);
        }
        assert_eq!(RELEASES.load(Ordering::Relaxed), cycle + 1);
    }
    Ok(())
}

#[cfg(unix)]
#[test]
fn warm_prefix_stays_inside_pinned_version() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut tree = Tree::open(dir.path(), 17)?;
    assert_eq!(
        tree.read_session(CachePolicy::Disabled)?
            .warm_prefix(u64::MAX, &mut [])?,
        0
    );
    tree.load_sorted(0, (0..128).map(|k| (k, k + 1)))?;
    let mut view = tree.read_session(CachePolicy::Disabled)?;
    assert_eq!(view.warm_prefix(0, &mut [])?, 0);
    assert_eq!(
        view.warm_prefix(1, &mut []).unwrap_err().kind(),
        io::ErrorKind::InvalidInput
    );
    let mut buf = [0u8; 37];
    assert_eq!(view.warm_prefix(39, &mut buf)?, 39);
    let end = view.warm_prefix(u64::MAX, &mut buf)?;
    assert!(end > 39);
    assert_eq!(view.page_file_len(), end);
    assert_eq!(view.warm_range(u64::MAX, u64::MAX, &mut [])?, 0);
    assert_eq!(view.warm_range(1, 0, &mut [])?, 0);
    let mut prefix = [0; 39];
    view.warm_prefix(39, &mut prefix)?;
    assert_eq!(view.warm_range(2, 37, &mut buf)?, 37);
    assert_eq!(buf, prefix[2..]);
    let mut tx = tree.begin_write();
    tx.put(1, 999);
    tx.commit()?;
    assert_eq!(view.warm_prefix(u64::MAX, &mut buf)?, end);
    assert_eq!(view.warm_range(end, 1, &mut [])?, 0);
    for pivot in [0, 2, 37, end - 1, end, u64::MAX] {
        assert_eq!(view.warm_rotated(pivot, &mut buf)?, end);
    }
    view.warm_rotated(37, &mut buf)?;
    assert_eq!(buf, prefix[..37]);
    assert!(view.warm_rotated(1, &mut []).is_err());
    assert_eq!(view.warm_range(end - 39, u64::MAX, &mut buf)?, 39);
    assert_eq!(view.get(&1)?, Some(2));
    assert_eq!(
        tree.read_session(CachePolicy::Disabled)?.get(&1)?,
        Some(999)
    );
    Ok(())
}

#[cfg(unix)]
#[test]
fn calibrated_warming_requires_space_and_strict_savings() -> io::Result<()> {
    use persist_collections::WarmPolicy;
    let mut p = WarmPolicy {
        available_bytes: 23,
        cold_ns: 7,
        hot_ns: 3,
        cold_touches: 5,
        setup_ns: 20,
    };
    assert!(!p.should_warm(23));
    p.setup_ns = 19;
    assert!(p.should_warm(23));
    assert!(!p.should_warm(24));
    assert!(!p.should_warm(0));
    p.cold_ns = 1;
    assert!(!p.should_warm(1));
    p.cold_ns = u64::MAX;
    p.setup_ns = u64::MAX;
    p.cold_touches = u64::MAX;
    assert!(p.should_warm(1));
    let dir = tempfile::tempdir()?;
    let mut tree = Tree::open(dir.path(), 17)?;
    tree.load_sorted(0, (0..32).map(|k| (k, k + 1)))?;
    let mut view = tree.read_session(CachePolicy::Disabled)?;
    assert_eq!(view.warm_if_beneficial(p, &mut [])?, 0);
    p.available_bytes = u64::MAX;
    let mut buf = [0; 31];
    assert_eq!(
        view.warm_if_beneficial(p, &mut buf)?,
        view.warm_prefix(u64::MAX, &mut buf)?
    );
    assert_eq!(view.get(&12)?, Some(13));
    Ok(())
}

#[test]
fn adaptive_leaf_budget_edges() {
    use persist_collections::LeafPlacement::*;
    let unit = std::num::NonZeroU32::new(8192).unwrap();
    assert_eq!(Dense.boundary(), None);
    assert_eq!(Boundary(unit).boundary(), Some(unit));
    let choose = |budget, dense_bytes, boundary_bytes| {
        Adaptive {
            unit,
            budget,
            dense_bytes,
            boundary_bytes,
        }
        .boundary()
    };
    assert_eq!(choose(0, 0, 0), Some(unit));
    assert_eq!(choose(0, 1, 1), None);
    assert_eq!(choose(9, 9, 10), None);
    assert_eq!(choose(10, 9, 10), Some(unit));
    assert_eq!(choose(0, u64::MAX, 1), Some(unit));
    assert_eq!(choose(0, 1, u64::MAX), None);
    assert_eq!(choose(u64::MAX, 0, u64::MAX), Some(unit));
}

#[test]
fn sample_placement_uses_encoder_and_rejects_overflow() -> io::Result<()> {
    use persist_collections::LeafPlacement;
    let estimate = |n, total, reserve| {
        LeafPlacement::estimate_predicted::<u64, u64, Postcard>(
            (0..n).map(|k| (k, k)),
            total,
            32.try_into().unwrap(),
            32.try_into().unwrap(),
            512,
            reserve,
        )
    };
    assert!(estimate(0, 1, 0).is_err());
    assert!(estimate(2, 1, 0).is_err());
    assert!(estimate(1, u64::MAX, 0).is_err());
    assert!(estimate(1, 1, u64::MAX).is_err());
    assert_eq!(estimate(0, 0, 0)?.boundary().unwrap().get(), 32);
    let sizes = |p| match p {
        LeafPlacement::Adaptive {
            dense_bytes,
            boundary_bytes,
            ..
        } => (dense_bytes, boundary_bytes),
        _ => unreachable!(),
    };
    let (d, b) = sizes(estimate(127, 127, 0)?);
    assert!(b >= d && d > 0);
    assert_eq!(
        sizes(estimate(127, 128, 1)?),
        ((d * 128).div_ceil(127) + 1, (b * 128).div_ceil(127) + 1)
    );
    Ok(())
}

#[test]
fn block_samples_are_ordered_even_at_integer_limits() {
    use persist_collections::stratified_blocks;
    let nz = |x| std::num::NonZeroU64::new(x).unwrap();
    assert!(stratified_blocks(5, nz(3), nz(2), || 0).is_err());
    for n in [6, 7, 8, u64::MAX] {
        for draw in [0, 1, 17, u64::MAX] {
            let blocks: Vec<_> = stratified_blocks(n, nz(3), nz(2), || draw)
                .unwrap()
                .collect();
            assert_eq!(blocks.len(), 3);
            assert!(blocks.iter().all(|b| b.end - b.start == 2 && b.end <= n));
            assert!(blocks.windows(2).all(|b| b[0].end <= b[1].start));
        }
    }
    assert_eq!(
        stratified_blocks(u64::MAX, nz(1), nz(1), || u64::MAX - 1)
            .unwrap()
            .next(),
        Some(u64::MAX - 1..u64::MAX)
    );
}

#[test]
fn known_payload_is_counted_once() -> io::Result<()> {
    use persist_collections::LeafPlacement;
    let estimate = |total, known| {
        LeafPlacement::estimate_with_payload::<u64, Vec<u8>, Postcard>(
            [(1, vec![7; 128])],
            total,
            4096.try_into().unwrap(),
            4096.try_into().unwrap(),
            0,
            0,
            known,
        )
    };
    let sizes = |p| match p {
        LeafPlacement::Adaptive {
            dense_bytes,
            boundary_bytes,
            ..
        } => (dense_bytes, boundary_bytes),
        _ => unreachable!(),
    };
    let (d, b) = sizes(estimate(1, None)?);
    assert_eq!(sizes(estimate(1, Some((128, 128)))?), (d, b));
    assert_eq!(
        sizes(estimate(3, Some((900, 128)))?),
        (900 + 3 * (d - 128), 900 + 3 * (b - 128))
    );
    assert!(estimate(1, Some((129, 128))).is_err());
    assert!(estimate(3, Some((127, 128))).is_err());
    assert!(estimate(3, Some((d + 1, d + 1))).is_err());
    assert!(estimate(3, Some((u64::MAX, 128))).is_err());
    Ok(())
}

#[cfg(unix)]
#[test]
fn observed_heat_stays_bound_to_the_published_file() -> io::Result<()> {
    use persist_collections::BinaryValue;
    let unit = 1.try_into().unwrap();
    let dir = tempfile::tempdir()?;
    let other = tempfile::tempdir()?;
    let create = |path: &std::path::Path| -> io::Result<_> {
        let mut t = DurableBPlusTree::<u64, BinaryValue, Postcard>::open(path, 17)?;
        t.load_sorted(0, (0..256).map(|k| (k, BinaryValue(vec![k as u8; 64]))))?;
        Ok(t)
    };
    let mut tree = create(dir.path())?;
    let mut v = tree.read_session(CachePolicy::Disabled)?;
    let mut h = v.leaf_heat(2.try_into().unwrap())?;
    for key in [0, 255] {
        assert_eq!(
            v.observe_binary(&key, unit, &mut h)?,
            v.get_binary(&key, unit)?
        );
    }
    assert_eq!(h.counts(), [1, 1]);
    assert_eq!(v.observed_pivot(&h, unit, unit)?, 0);
    v.observe_binary(&0, unit, &mut h)?;
    assert_eq!(v.observed_pivot(&h, 4.try_into().unwrap(), unit)?, 0);
    let end = v.page_file_len();
    assert_eq!(v.warm_correction(&h, unit, 0, 1, 7)?, Some(0..7));
    assert_eq!(
        v.warm_correction(&h, unit, 0, 1, u64::MAX)?,
        Some(0..end.div_ceil(2))
    );
    assert_eq!(v.warm_correction(&h, unit, 1, end - 1, 7)?, None);
    assert_eq!(v.warm_correction(&h, unit, 1, end, 7)?, Some(0..7));
    assert_eq!(v.warm_correction(&h, unit, u64::MAX, 1, 0)?, None);
    drop(v);
    let same = tree.read_session(CachePolicy::Disabled)?;
    assert_eq!(
        same.observed_pivot(&h, unit, unit)?,
        same.page_file_len() / 2
    );
    let mut foreign = create(other.path())?.read_session(CachePolicy::Disabled)?;
    assert_eq!(foreign.observed_pivot(&h, unit, unit)?, 0);
    assert_eq!(foreign.warm_correction(&h, unit, 0, 1, 7)?, None);
    foreign.observe_binary(&0, unit, &mut h)?;
    assert_eq!(h.samples(), 3);
    let mut tx = tree.begin_write();
    tx.put(0, BinaryValue(vec![1]));
    tx.commit()?;
    assert_eq!(
        tree.read_session(CachePolicy::Disabled)?
            .observed_pivot(&h, unit, unit)?,
        0
    );
    h.reset();
    assert_eq!(h.samples(), 0);
    assert_eq!(h.counts(), [0, 0]);
    Ok(())
}

#[test]
fn admission_is_only_consulted_after_a_miss() -> io::Result<()> {
    use persist_collections::BinaryValue;
    let dir = tempfile::tempdir()?;
    let mut db = DurableBPlusTree::<u64, BinaryValue, Postcard>::open(dir.path(), 1)?;
    db.load_sorted(0, [(1, BinaryValue(vec![])), (2, BinaryValue(vec![1, 2]))])?;
    let group = Group::new(db.read_session(CachePolicy::Disabled)?, 1);
    let mut reader = group.reader(Shared(Fifo), 1);
    let unit = std::num::NonZeroU64::MIN;
    for _ in 0..2 {
        assert_eq!(
            reader.get_binary_with_admission(&2, unit, |k, len| {
                assert_eq!((*k, len), (2, Some(2)));
                false
            })?,
            Some(BinaryValue(vec![1, 2]))
        );
    }
    assert_eq!(reader.sample().misses, 2);
    assert_eq!(
        reader.get_binary_with_admission(&1, unit, |_, len| {
            assert_eq!(len, Some(0));
            true
        })?,
        Some(BinaryValue(vec![]))
    );
    assert_eq!(
        reader.get_with_admission(&1, |_, _| panic!())?,
        Some(BinaryValue(vec![]))
    );
    assert_eq!(
        reader.get_binary_with_admission(&3, unit, |_, len| {
            assert_eq!(len, None);
            false
        })?,
        None
    );
    assert_eq!(reader.sample().evictions, 0);
    let mut other = group.reader(Shared(Lru), 0);
    assert_eq!(
        other.get_with_admission(&1, |_, _| panic!())?,
        Some(BinaryValue(vec![]))
    );
    assert_eq!(other.get(&3)?, None);
    assert_eq!(reader.get_with_admission(&3, |_, _| panic!())?, None);
    reader.switch(Bypass);
    assert_eq!(
        reader.get_with_admission(&2, |_, _| panic!())?,
        Some(BinaryValue(vec![1, 2]))
    );
    Ok(())
}

#[test]
fn shadow_fifo_keeps_sampling_through_bypass_and_does_not_promote_hits() {
    use persist_collections::result_cache::ShadowFifo;
    let mut shadow = ShadowFifo::new(2.try_into().unwrap(), 2.try_into().unwrap());
    let mut read = |key| shadow.observe(&key, u64::MAX, u64::MAX);
    assert_eq!(read(1), None);
    assert_eq!(read(2), Some(Bypass));
    assert_eq!(read(1), None);
    assert_eq!(read(3), None);
    assert_eq!(read(1), None);
    assert_eq!(read(2), Some(Bypass));
    assert_eq!(read(1), None);
    assert_eq!(read(2), Some(Local(Fifo)));
}
