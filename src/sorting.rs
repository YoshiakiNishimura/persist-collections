//! Stable ordering of finite collections, preserving repeated values.
use persist_collections_proof_kernel::sorting::{self, Sequence};
use std::{cmp::Ordering, vec::IntoIter};

pub(crate) struct Run<'a, T, F> {
    pub(crate) values: Vec<T>,
    pub(crate) compare: &'a F,
}

pub(crate) struct Merge<'a, T, F> {
    left: IntoIter<T>,
    right: IntoIter<T>,
    output: Run<'a, T, F>,
}

impl<'a, T, F: Fn(&T, &T) -> Ordering> Sequence for Run<'a, T, F> {
    type Cursor = Merge<'a, T, F>;

    fn split(mut self, at: usize) -> (Self, Self) {
        let values = self.values.split_off(at);
        let compare = self.compare;
        (self, Self { values, compare })
    }

    fn begin(self, right: Self) -> Self::Cursor {
        let values = Vec::with_capacity(self.values.len() + right.values.len());
        Merge {
            left: self.values.into_iter(),
            right: right.values.into_iter(),
            output: Run {
                values,
                compare: self.compare,
            },
        }
    }
    fn compare_heads(cursor: &Self::Cursor) -> Option<bool> {
        let left = cursor.left.as_slice().first()?;
        let right = cursor.right.as_slice().first()?;
        Some((cursor.output.compare)(left, right) != Ordering::Greater)
    }
    fn move_left(cursor: &mut Self::Cursor) {
        cursor
            .output
            .values
            .push(cursor.left.next().expect("left head exists"));
    }
    fn move_right(cursor: &mut Self::Cursor) {
        cursor
            .output
            .values
            .push(cursor.right.next().expect("right head exists"));
    }
    fn finish(mut cursor: Self::Cursor) -> Self {
        cursor.output.values.extend(cursor.left);
        cursor.output.values.extend(cursor.right);
        cursor.output
    }
}

/// Stable ascending sort. Consumes the input without cloning elements.
pub fn sort<T: Ord>(values: impl IntoIterator<Item = T>) -> Vec<T> {
    sort_by(values, Ord::cmp)
}

/// Stable merge sort with a caller-supplied total preorder. Equal elements
/// retain their input order. Uses O(n log n) time and O(n) auxiliary space.
pub fn sort_by<T>(
    values: impl IntoIterator<Item = T>,
    compare: impl Fn(&T, &T) -> Ordering,
) -> Vec<T> {
    let values: Vec<_> = values.into_iter().collect();
    let n = values.len();
    sorting::sort(
        Run {
            values,
            compare: &compare,
        },
        n,
    )
    .values
}
