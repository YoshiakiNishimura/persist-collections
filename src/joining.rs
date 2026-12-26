//! A relation on two occurrence streams, evaluated in left-major order.
use crate::{folding::Input, mapping::Test};
use persist_collections_proof_kernel::{
    folding::Source,
    joining::{Product, Replay},
    mapping::Restricted,
};

struct Buffer<I: IntoIterator> {
    pending: Option<I>,
    rows: Vec<I::Item>,
    position: usize,
}

impl<T: Clone, I: IntoIterator<Item: Clone>> Replay<T> for Buffer<I> {
    type Right = I::Item;

    fn restart(&mut self) {
        if let Some(input) = self.pending.take() {
            self.rows = input.into_iter().collect();
        }
        self.position = 0;
    }

    fn pull(&mut self) -> Option<Self::Right> {
        let item = self.rows.get(self.position)?.clone();
        self.position += 1;
        Some(item)
    }

    fn duplicate(&self, item: &T) -> T {
        item.clone()
    }
}

/// Inner join of two finite inputs. Each pair satisfying the relation is
/// emitted once per pair of occurrences, in left then right iteration order.
///
/// The first left item triggers buffering the right input once. The product
/// is streamed. Pass borrowed rows to avoid cloning owned data per candidate.
/// Takes O(m*n) comparisons and O(n) additional storage for n right items.
pub fn join<L: Clone, R: Clone>(
    left: impl IntoIterator<Item = L>,
    right: impl IntoIterator<Item = R>,
    relation: impl Fn(&L, &R) -> bool,
) -> impl Iterator<Item = (L, R)> {
    let mut stream = Restricted {
        input: Product {
            left: Input(left.into_iter()),
            right: Buffer {
                pending: Some(right),
                rows: Vec::new(),
                position: 0,
            },
            current: None,
        },
        predicate: Test(move |pair: &(L, R)| relation(&pair.0, &pair.1)),
    };
    std::iter::from_fn(move || stream.next_item()).fuse()
}
