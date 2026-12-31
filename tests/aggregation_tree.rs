use persist_collections::{
    AggregationTree, ApplyBatch, Collection, Maximum, Minimum, OrderedAddresses, ReplaceAt,
    VecChange, ViaMonoid, apply,
    logical::typed::laws::{Concat, WrappingProduct},
};
use std::io;

#[test]
fn mixed_history_matches_full_recomputation() -> io::Result<()> {
    let mut values = Vec::<i32>::new();
    let mut lo = AggregationTree::new([], Minimum);
    let mut hi = AggregationTree::new([], Maximum);
    let mut text = AggregationTree::new([], Concat);
    assert_eq!(lo.total(), None);
    assert_eq!(hi.total(), None);
    assert!(text.total().is_empty());
    let mut seed = 7u64;
    let label = |v: &i32| {
        if *v == 0 {
            String::new()
        } else {
            format!("茶{v}🦀")
        }
    };
    for i in 0..4000 {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        let n = values.len();
        let v = ((seed >> 32) % 11) as i32 - 5;
        let pos = (seed >> 16) as usize;
        if n == 0 || (seed.is_multiple_of(3) && n < 100) {
            let at = pos % (n + 1);
            lo.insert(at, v)?;
            hi.insert(at, v)?;
            text.insert(at, label(&v))?;
            values.insert(at, v);
        } else if seed % 3 == 1 {
            let at = pos % n;
            lo.delete(at)?;
            hi.delete(at)?;
            text.delete(at)?;
            values.remove(at);
        } else {
            let at = pos % n;
            apply(&mut lo, ReplaceAt { at, value: v })?;
            hi.apply(VecChange::Replace { at, value: v })?;
            text.replace(at, label(&v))?;
            values[at] = v;
        }
        assert_eq!(lo.total(), values.iter().copied().min());
        assert_eq!(hi.total(), values.iter().copied().max());
        let expected: String = values.iter().map(label).collect();
        assert_eq!(text.total().len(), expected.len());
        assert_eq!(text.total().to_string(), expected, "edit {i}");
        assert!(lo.entries().eq(values.iter().enumerate()));
        assert_eq!(lo.at(values.len() / 2), values.get(values.len() / 2));
        assert!(
            hi.entries_in(1..5)
                .eq(values.iter().enumerate().skip(1).take(4))
        );
    }
    Ok(())
}

#[test]
fn old_tree_and_rope_survive_rotations_and_failed_edits() -> io::Result<()> {
    let mut tree = AggregationTree::new(["a", "b", "c"].map(String::from), Concat);
    let old = tree.clone();
    let saved = tree.total();
    for _ in 0..128 {
        tree.insert(0, "x".into())?;
    }
    assert_eq!(saved.to_string(), "abc");
    assert_eq!(old.total().to_string(), "abc");
    let current = tree.total().to_string();
    assert_eq!(current, "x".repeat(128) + "abc");
    assert!(tree.delete(tree.len()).is_err());
    assert!(tree.insert(tree.len() + 1, "bad".into()).is_err());
    assert!(tree.replace(tree.len(), "bad".into()).is_err());
    assert!(
        apply(
            &mut tree,
            ApplyBatch(vec![
                VecChange::Push("ok".into()),
                VecChange::Remove { at: 999 }
            ])
        )
        .is_err()
    );
    assert_eq!(tree.total().to_string(), current);
    Ok(())
}

#[test]
fn existing_noninvertible_monoid() -> io::Result<()> {
    let mut tree = AggregationTree::new([2u64, 0, 3], ViaMonoid(WrappingProduct));
    assert_eq!(tree.total(), 0);
    tree.delete(1)?;
    assert_eq!(tree.total(), 6);
    tree.delete(0)?;
    tree.delete(0)?;
    assert_eq!(tree.total(), 1);
    Ok(())
}
