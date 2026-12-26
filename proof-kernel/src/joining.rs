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

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum JoinStrategy {
    Auto,
    NestedLoop,
    Hash,
    Merge,
    Index,
}

pub fn choose(
    request: JoinStrategy,
    equality: bool,
    hashable: bool,
    ordered: bool,
    indexed: bool,
) -> Option<JoinStrategy> {
    use JoinStrategy::*;
    match request {
        Auto => {
            if equality && indexed {
                Some(Index)
            } else if equality && ordered {
                Some(Merge)
            } else if equality && hashable {
                Some(Hash)
            } else {
                Some(NestedLoop)
            }
        }
        NestedLoop => Some(NestedLoop),
        Hash if equality && hashable => Some(Hash),
        Merge if equality && ordered => Some(Merge),
        Index if equality && indexed => Some(Index),
        _ => None,
    }
}

// Keep formatting on the same write_str primitive supported by Aeneas
// for smaller enums. Rust derives a different helper for five variants.
impl core::fmt::Debug for JoinStrategy {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Auto => f.write_str("Auto"),
            Self::NestedLoop => f.write_str("NestedLoop"),
            Self::Hash => f.write_str("Hash"),
            Self::Merge => f.write_str("Merge"),
            Self::Index => f.write_str("Index"),
        }
    }
}

fn improve(
    best: (JoinStrategy, u64),
    path: JoinStrategy,
    work: Option<u64>,
) -> (JoinStrategy, u64) {
    match work {
        Some(w) if w < best.1 => (path, w),
        _ => best,
    }
}

/// None excludes a path. Strict comparison preserves the first minimum.
pub fn cheapest(
    nested: u64,
    merge: Option<u64>,
    index: Option<u64>,
    hash: Option<u64>,
) -> JoinStrategy {
    use JoinStrategy::*;
    let best = improve((NestedLoop, nested), Merge, merge);
    let best = improve(best, Index, index);
    improve(best, Hash, hash).0
}
