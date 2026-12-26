//! Ordered selection over finite collections.
use crate::{
    Collection, Matching, fold, restrict,
    rewrite::{self, Order},
};

/// Keep feasible occurrences not strictly dominated by any feasible occurrence.
/// Both functions must be pure: the collection is scanned again for each
/// feasible candidate. Addresses, ties and traversal order are preserved.
pub fn pareto<C: Collection + ?Sized>(
    rows: &C,
    feasible: impl Fn(&C::Item) -> bool,
    dominates: impl Fn(&C::Item, &C::Item) -> bool,
) -> impl Iterator<Item = (C::Address, &C::Item)> {
    restrict(
        rows,
        Matching(move |_, item: &C::Item| {
            let keep = rewrite::conjunction(
                &feasible,
                |x: &C::Item| {
                    let better =
                        rewrite::conjunction(&feasible, |y| dominates(y, x), Order::Written);
                    restrict(rows, Matching(|_, y: &C::Item| better(y)))
                        .next()
                        .is_none()
                },
                Order::Written,
            );
            keep(item)
        }),
    )
}

/// First minimum in traversal order, evaluating each key exactly once.
pub fn argmin_by_key<T, K: Ord>(
    items: impl IntoIterator<Item = T>,
    key: impl Fn(&T) -> K,
) -> Option<T> {
    minimum(items, key, |_| false).0
}

fn minimum<T, K: Ord>(
    items: impl IntoIterator<Item = T>,
    key: impl Fn(&T) -> K,
    marked: impl Fn(&T) -> bool,
) -> (Option<T>, bool) {
    let project = |item| (key(&item), item);
    let (best, seen) = fold(
        items,
        (None, false),
        rewrite::mapped_step(
            project,
            |(best, seen): (Option<(K, T)>, bool), candidate| {
                let seen = seen || marked(&candidate.1);
                let winner = match best {
                    Some(old) if old.0 <= candidate.0 => old,
                    _ => candidate,
                };
                (Some(winner), seen)
            },
        ),
    );
    (best.map(|(_, x)| x), seen)
}

/// Rank only survivors and observe incumbent membership in that same pass.
pub(crate) fn rank<P: Copy + Eq, V>(
    items: impl IntoIterator<Item = (P, V)>,
    old: Option<P>,
    score: impl Fn(&V) -> u64,
) -> Option<(P, bool)> {
    let (best, valid) = minimum(
        items,
        |(p, c)| (score(c), Some(*p) != old),
        |(p, _)| Some(*p) == old,
    );
    best.map(|(winner, _)| (winner, valid))
}
