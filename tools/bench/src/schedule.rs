//! Trial orders. Engines are compared inside one run, so the order must not
//! favour one of them: every arm visits every position equally often.

/// `items` rotated left by `shift`: `items[shift:] + items[:shift]`.
pub fn rotated<T: Clone>(items: &[T], shift: usize) -> Vec<T> {
    if items.is_empty() {
        return Vec::new();
    }
    let shift = shift % items.len();
    items[shift..]
        .iter()
        .chain(&items[..shift])
        .cloned()
        .collect()
}

/// A rotation that is also reversed in the second half of the rounds, so each
/// arm follows and precedes every other arm equally often.
pub fn balanced<T: Clone>(items: &[T], round: usize) -> Vec<T> {
    let mut order = rotated(items, round);
    if round >= items.len() {
        order.reverse();
    }
    order
}

/// A pair in either order: reversed when `flip` holds.
pub fn alternated<T: Copy>(pair: [T; 2], flip: bool) -> [T; 2] {
    if flip { [pair[1], pair[0]] } else { pair }
}

/// All orders of the items in lexicographic order of positions, as
/// `itertools.permutations` yields them.
pub fn permutations<T: Clone>(items: &[T]) -> Vec<Vec<T>> {
    fn extend<T: Clone>(
        items: &[T],
        used: &mut Vec<bool>,
        current: &mut Vec<T>,
        out: &mut Vec<Vec<T>>,
    ) {
        if current.len() == items.len() {
            out.push(current.clone());
            return;
        }
        for i in 0..items.len() {
            if !used[i] {
                used[i] = true;
                current.push(items[i].clone());
                extend(items, used, current, out);
                current.pop();
                used[i] = false;
            }
        }
    }
    let mut out = Vec::new();
    extend(
        items,
        &mut vec![false; items.len()],
        &mut Vec::new(),
        &mut out,
    );
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn orders_are_balanced() {
        assert_eq!(rotated(&[1, 2, 3], 4), [2, 3, 1]);
        assert_eq!(balanced(&[1, 2, 3], 4), [1, 3, 2]);
        assert_eq!(alternated([1, 2], true), [2, 1]);
        let orders = permutations(&["a", "b", "c"]);
        assert_eq!(orders.len(), 6);
        assert_eq!(orders[0], ["a", "b", "c"]);
        assert_eq!(orders[3], ["b", "c", "a"]);
        // Over one cycle of rounds each arm holds each position twice.
        for position in 0..3 {
            for arm in 1..=3 {
                let visits = (0..6).filter(|&r| balanced(&[1, 2, 3], r)[position] == arm);
                assert_eq!(visits.count(), 2);
            }
        }
    }
}
