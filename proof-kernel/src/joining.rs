//! Left-major Cartesian source. The relation is applied by mapping::Restricted.
use crate::folding::Source;

/// The first restart materializes a finite right input. Later restarts rewind it.
pub trait Replay<T> {
    type Right;
    fn restart(&mut self);
    fn pull(&mut self) -> Option<Self::Right>;
    fn duplicate(&self, value: &T) -> T;
}

pub struct Product<L, R, T> {
    pub left: L,
    pub right: R,
    pub current: Option<T>,
}

impl<T, L: Source<Item = T>, R: Replay<T>> Source for Product<L, R, T> {
    type Item = (T, R::Right);

    fn next_item(&mut self) -> Option<Self::Item> {
        if let Some(x) = self.current.take() {
            if let Some(y) = self.right.pull() {
                let pair = (self.right.duplicate(&x), y);
                self.current = Some(x);
                return Some(pair);
            }
        }
        match self.left.next_item() {
            None => None,
            Some(x) => {
                self.right.restart();
                match self.right.pull() {
                    None => None,
                    Some(y) => {
                        let pair = (self.right.duplicate(&x), y);
                        self.current = Some(x);
                        Some(pair)
                    }
                }
            }
        }
    }
}
