//! Stable merge sort. Storage supplies moves and the requested comparison.
pub trait Sequence: Sized {
    type Cursor;
    fn split(self, at: usize) -> (Self, Self);
    fn begin(self, right: Self) -> Self::Cursor;
    fn compare_heads(cursor: &Self::Cursor) -> Option<bool>;
    fn move_left(cursor: &mut Self::Cursor);
    fn move_right(cursor: &mut Self::Cursor);
    fn finish(cursor: Self::Cursor) -> Self;
}

fn merge<S: Sequence>(left: S, right: S) -> S {
    let mut cursor = left.begin(right);
    while let Some(left_first) = S::compare_heads(&cursor) {
        if left_first {
            S::move_left(&mut cursor);
        } else {
            S::move_right(&mut cursor);
        }
    }
    S::finish(cursor)
}

/// The caller supplies the exact input length.
pub fn sort<S: Sequence>(input: S, len: usize) -> S {
    if len < 2 {
        return input;
    }
    let right_len = len / 2;
    let left_len = len - right_len;
    let (left, right) = input.split(left_len);
    merge(sort(left, left_len), sort(right, right_len))
}
