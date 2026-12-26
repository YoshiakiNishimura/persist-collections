use persist_collections::{
    AggregateStrategy::{Delta, Full, Tree},
    AggregateWorkload, Auto, MappedSum, Maximum, Minimum, VecChange, ViaMonoid,
    logical::typed::laws::{Concat, Scale, Utf8Bytes, Widen, WrappingProduct, WrappingSum},
};
use std::io;

fn forecast(reads: u64, updates: u64, shifts: u64) -> AggregateWorkload {
    AggregateWorkload {
        reads,
        updates,
        shifts,
    }
}

#[test]
fn capability_gates_and_costs() {
    let rows = vec![1u64; 128];
    for (w, expected) in [
        (forecast(1, 200, 0), Full),
        (forecast(500, 10, 0), Delta),
        (forecast(10, 200, 200), Tree),
    ] {
        let plan = Auto.explain_aggregate(&rows, &MappedSum(Scale(2)), w);
        assert_eq!(plan.strategy, expected);
        assert!(plan.delta.is_some());
    }
    let hot = forecast(500, 10, 0);
    assert_eq!(Auto.explain_aggregate(&rows, &Maximum, hot).strategy, Tree);
    assert_eq!(
        Auto.explain_aggregate(&rows, &ViaMonoid(WrappingSum), hot)
            .strategy,
        Delta
    );
    assert!(Auto.aggregate_with(rows.clone(), Minimum, Delta).is_err());
    assert!(
        Auto.aggregate_with(rows.clone(), ViaMonoid(WrappingProduct), Delta)
            .is_err()
    );
    assert!(
        Auto.aggregate_with(vec![1u32], MappedSum(Widen), Delta)
            .is_err()
    );
    assert!(
        Auto.aggregate_with(vec!["a".to_string()], Concat, Delta)
            .is_err()
    );
    let p = Auto.explain_aggregate(
        &rows,
        &MappedSum(Scale(2)),
        forecast(u64::MAX, u64::MAX, u64::MAX),
    );
    assert_eq!(p.strategy, Full);
    assert_eq!(p.full.work_units, u64::MAX);
}

#[test]
fn mixed_history_and_replanning() -> io::Result<()> {
    let mut rows: Vec<u64> = (0..128).collect();
    let mut plans = [Full, Delta, Tree].map(|s| {
        Auto.aggregate_with(rows.clone(), MappedSum(Scale(7)), s)
            .unwrap()
    });
    let mut adaptive = Auto.aggregate(rows.clone(), MappedSum(Scale(7)), forecast(0, 0, 0));
    for i in 0..900usize {
        let at = i * 31 % rows.len();
        let value = u64::MAX - i as u64;
        let change = || match i % 3 {
            0 => VecChange::Insert { at, value },
            1 => VecChange::Replace { at, value },
            _ => VecChange::Remove { at },
        };
        persist_collections::apply(&mut rows, change())?;
        let expected = rows
            .iter()
            .copied()
            .fold(0u64, u64::wrapping_add)
            .wrapping_mul(7);
        for view in &mut plans {
            view.apply(change())?;
            assert!(view.delete(rows.len()).is_err());
            assert_eq!(view.total(), expected);
        }
        adaptive.apply(change())?;
        let (w, path) = match i % 3 {
            0 => (forecast(400, 5, 0), Delta),
            1 => (forecast(10, 200, 200), Tree),
            _ => (forecast(1, 200, 0), Full),
        };
        adaptive.replan(w);
        assert_eq!(adaptive.plan().strategy, path);
        assert_eq!(adaptive.plan().entries, rows.len());
        assert_eq!(adaptive.total(), expected);
    }
    Ok(())
}

#[test]
fn arrays_keep_shape_and_inverse_wraps() -> io::Result<()> {
    let w = forecast(100, 50, 50);
    let mut a = Auto.aggregate([1u64; 128], ViaMonoid(WrappingSum), w);
    assert_eq!(a.plan().strategy, Delta);
    for path in [Full, Delta, Tree] {
        let mut v = Auto.aggregate_with([1u64; 128], ViaMonoid(WrappingSum), path)?;
        assert!(v.insert(0, 17).is_err());
        assert!(v.delete(0).is_err());
        assert!(v.apply(VecChange::Push(2)).is_err());
        v.replace(32, u64::MAX)?;
        assert_eq!(v.total(), 126);
    }
    a.replan(forecast(0, 0, 0));
    assert!(a.delete(0).is_err());
    Ok(())
}

#[test]
fn empty_unicode_noncommutative_and_duplicate_values() -> io::Result<()> {
    for s in [Full, Delta, Tree] {
        let mut v = Auto.aggregate_with(Vec::<String>::new(), MappedSum(Utf8Bytes), s)?;
        v.insert(0, "茶".into())?;
        v.insert(0, "🦀".into())?;
        assert_eq!(v.total(), 7);
        v.delete(0)?;
        v.delete(0)?;
        assert_eq!(v.total(), 0);
    }
    let mut v = Auto.aggregate(vec!["a".to_string(); 64], Concat, forecast(0, 0, 0));
    v.replace(1, "茶".into())?;
    v.replan(forecast(300, 10, 0));
    assert_eq!(v.plan().strategy, Tree);
    v.insert(1, "b".into())?;
    v.delete(0)?;
    v.replan(forecast(0, 0, 0));
    assert_eq!(v.total().to_string(), "b茶".to_owned() + &"a".repeat(62));
    for s in [Full, Tree] {
        let mut v = Auto.aggregate_with(vec![1, 1, 3], Minimum, s)?;
        v.delete(0)?;
        assert_eq!(v.total(), Some(1));
        v.delete(0)?;
        assert_eq!(v.total(), Some(3));
        v.delete(0)?;
        assert_eq!(v.total(), None);
    }
    Ok(())
}

#[test]
fn adaptive_cycles() -> io::Result<()> {
    let mut rows = vec![1u64; 128];
    let mut v = Auto.adaptive_aggregate(rows.clone(), MappedSum(Scale(1)), 128.try_into().unwrap());
    let sum = |r: &[u64]| r.iter().copied().fold(0u64, u64::wrapping_add);
    for round in 1..=10 {
        for _ in 0..128 {
            assert_eq!(v.total(), sum(&rows));
        }
        assert_eq!(v.pending(), Some(Delta));
        assert_eq!(v.plan().strategy, Full);
        for _ in 0..128 {
            assert_eq!(v.total(), sum(&rows));
        }
        assert_eq!(v.plan().strategy, Delta);
        for i in 0..128 {
            v.insert(0, i)?;
            rows.insert(0, i);
            v.delete(100)?;
            rows.remove(100);
        }
        assert_eq!(v.plan().strategy, Tree);
        assert_eq!(v.plan().workload.shifts, 128);
        assert_eq!(v.total(), sum(&rows));
        for i in 0..255 {
            v.replace(i % 128, u64::MAX - i as u64)?;
            rows[i % 128] = u64::MAX - i as u64;
        }
        assert_eq!(v.plan().strategy, Full);
        assert_eq!(v.switches(), round * 3);
        assert_eq!(v.observed(), AggregateWorkload::default());
    }
    assert_eq!(v.total(), sum(&rows));
    Ok(())
}

#[test]
fn migration_and_observation() -> io::Result<()> {
    let mut v = Auto.adaptive_aggregate([1u64; 128], MappedSum(Scale(1)), 2.try_into().unwrap());
    for _ in 0..10 {
        assert_eq!(v.total(), 128);
        assert!(v.delete(0).is_err());
        assert!(v.replace(128, 9).is_err());
        assert_eq!(v.observed(), forecast(1, 0, 0));
        assert_eq!(v.total(), 128);
        assert_eq!(v.plan().delta.unwrap().work_units, 258);
        assert_eq!(v.plan().full.work_units, 256);
        assert_eq!(v.pending(), None);
    }
    let mut c =
        Auto.adaptive_aggregate(vec![String::from("あ"); 32], Concat, 8.try_into().unwrap());
    c.apply(VecChange::Push("x".into()))?;
    c.delete(32)?;
    assert_eq!(c.observed(), forecast(0, 2, 0));
    for _ in 0..14 {
        assert_eq!(c.total().to_string(), "あ".repeat(32));
    }
    assert_eq!(c.plan().strategy, Tree);
    assert!(c.plan().delta.is_none());
    c.insert(0, "abc".into())?;
    assert_eq!(c.total().to_string(), format!("abc{}", "あ".repeat(32)));
    Ok(())
}
