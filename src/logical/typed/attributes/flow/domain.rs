//! Domains over one fixed logical schema. Attribute numbers are witness IDs,
//! including hidden inputs. Never combine unrelated schema namespaces.
use super::{FunctionalDependency as Fd, Support, analysis::Cardinality};
use std::collections::{BTreeMap, BTreeSet};

pub trait Lattice: Eq + Clone {
    fn meet(&self, other: &Self) -> Self;
    fn join(&self, other: &Self) -> Self;
    fn refines(&self, other: &Self) -> bool {
        self.meet(other) == *self
    }
}
impl Lattice for Cardinality {
    fn meet(&self, b: &Self) -> Self {
        (*self).meet(*b)
    }
    fn join(&self, b: &Self) -> Self {
        (*self).join(*b)
    }
}

/// Must facts: a stronger state contains more certified propositions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Guarantees<F>(pub BTreeSet<F>);
impl<F: Clone + Ord> Lattice for Guarantees<F> {
    fn meet(&self, b: &Self) -> Self {
        Self(self.0.union(&b.0).cloned().collect())
    }
    fn join(&self, b: &Self) -> Self {
        Self(self.0.intersection(&b.0).cloned().collect())
    }
}
impl<F> Default for Guarantees<F> {
    fn default() -> Self {
        Self(BTreeSet::new())
    }
}
pub type Keys = Guarantees<Support>;
pub type Dependencies = Guarantees<Fd>;
/// Ordered tuple inclusion within this relation, with one pair per position.
/// Independent singleton inclusions do not establish tuple inclusion.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Inclusion(pub Vec<(usize, usize)>);
pub type Inclusions = Guarantees<Inclusion>;
/// Evidence of factorization through an input projection, not a minimal read set.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Reads {
    pub inputs: Support,
    pub output: usize,
}
pub type Supports = Guarantees<Reads>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Interval<T>(Bound<T>);
#[derive(Clone, Debug, PartialEq, Eq)]
enum Bound<T> {
    Any,
    Empty,
    Closed(T, T),
}
impl<T: Ord> Interval<T> {
    pub fn closed(l: T, h: T) -> Self {
        Self(if l > h {
            Bound::Empty
        } else {
            Bound::Closed(l, h)
        })
    }
    pub fn any() -> Self {
        Self(Bound::Any)
    }
    pub fn empty() -> Self {
        Self(Bound::Empty)
    }
    pub fn endpoints(&self) -> Option<(&T, &T)> {
        match &self.0 {
            Bound::Closed(a, b) => Some((a, b)),
            _ => None,
        }
    }
}
impl<T: Ord + Clone> Lattice for Interval<T> {
    fn meet(&self, b: &Self) -> Self {
        use Bound::*;
        match (&self.0, &b.0) {
            (Empty, _) | (_, Empty) => Self::empty(),
            (Any, _) => b.clone(),
            (_, Any) => self.clone(),
            (Closed(l, h), Closed(x, y)) => Self::closed(l.max(x).clone(), h.min(y).clone()),
        }
    }
    fn join(&self, b: &Self) -> Self {
        use Bound::*;
        match (&self.0, &b.0) {
            (Any, _) | (_, Any) => Self::any(),
            (Empty, _) => b.clone(),
            (_, Empty) => self.clone(),
            (Closed(l, h), Closed(x, y)) => Self::closed(l.min(x).clone(), h.max(y).clone()),
        }
    }
}
/// Missing entries are top. Keep the sparse representation canonical.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ranges<T>(BTreeMap<usize, Interval<T>>);
impl<T: Ord + Clone> Ranges<T> {
    pub fn get(&self, i: usize) -> Interval<T> {
        self.0.get(&i).cloned().unwrap_or_else(Interval::any)
    }
    pub fn constrain(&mut self, i: usize, b: Interval<T>) -> bool {
        let old = self.get(i);
        let next = old.meet(&b);
        if next == old {
            return false;
        }
        self.0.insert(i, next);
        true
    }
}
impl<T: Ord + Clone> Lattice for Ranges<T> {
    fn meet(&self, b: &Self) -> Self {
        let mut out = self.clone();
        for (&i, v) in &b.0 {
            out.constrain(i, v.clone());
        }
        out
    }
    fn join(&self, b: &Self) -> Self {
        let mut out = Self(BTreeMap::new());
        for (&i, v) in &self.0 {
            out.constrain(i, v.join(&b.get(i)));
        }
        out
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Product<T> {
    pub card: Cardinality,
    pub ranges: Ranges<T>,
    pub keys: Keys,
    pub fds: Dependencies,
    pub inclusions: Inclusions,
    pub supports: Supports,
}
impl<T: Ord + Clone> Lattice for Product<T> {
    fn meet(&self, b: &Self) -> Self {
        Self {
            card: self.card.meet(b.card),
            ranges: self.ranges.meet(&b.ranges),
            keys: self.keys.meet(&b.keys),
            fds: self.fds.meet(&b.fds),
            inclusions: self.inclusions.meet(&b.inclusions),
            supports: self.supports.meet(&b.supports),
        }
    }
    fn join(&self, b: &Self) -> Self {
        Self {
            card: self.card.join(b.card),
            ranges: self.ranges.join(&b.ranges),
            keys: self.keys.join(&b.keys),
            fds: self.fds.join(&b.fds),
            inclusions: self.inclusions.join(&b.inclusions),
            supports: self.supports.join(&b.supports),
        }
    }
}
impl<T: Ord + Clone> Product<T> {
    pub fn top() -> Self {
        Self {
            card: Cardinality::TOP,
            ranges: Ranges(BTreeMap::new()),
            keys: Keys::default(),
            fds: Dependencies::default(),
            inclusions: Inclusions::default(),
            supports: Supports::default(),
        }
    }
    /// A finite, rule-based reduction. Only existing endpoints and IDs occur.
    pub fn reduce(mut self) -> Reduced<T> {
        for read in &self.supports.0 {
            self.fds.0.insert(Fd {
                determinant: read.inputs.clone(),
                dependent: [read.output].into(),
            });
        }
        loop {
            let mut changed = false;
            for link in &self.inclusions.0 {
                for &(i, j) in &link.0 {
                    changed |= self.ranges.constrain(i, self.ranges.get(j));
                }
            }
            if !changed {
                break;
            }
        }
        let mut constants = Support::new();
        for (&i, b) in &self.ranges.0 {
            match &b.0 {
                Bound::Empty => {
                    self.card = self.card.meet(Cardinality::EMPTY);
                    constants.insert(i);
                }
                Bound::Closed(l, h) if l == h => {
                    constants.insert(i);
                }
                _ => (),
            }
        }
        loop {
            let n = constants.len();
            for fd in &self.fds.0 {
                if fd.determinant.is_subset(&constants) {
                    constants.extend(&fd.dependent)
                }
            }
            if constants.len() == n {
                break;
            }
        }
        if self.keys.0.iter().any(|k| k.is_subset(&constants)) {
            self.card = self.card.meet(Cardinality::AT_MOST_ONE)
        }
        for i in constants {
            self.fds.0.insert(Fd {
                determinant: Support::new(),
                dependent: [i].into(),
            });
        }
        if self.card.refines(Cardinality::AT_MOST_ONE) {
            self.keys.0.insert(Support::new());
        }
        Reduced(self)
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reduced<T>(Product<T>);
impl<T> Reduced<T> {
    pub fn facts(&self) -> &Product<T> {
        &self.0
    }
    pub(super) fn into_inner(self) -> Product<T> {
        self.0
    }
}
impl<T: Ord + Clone> Lattice for Reduced<T> {
    fn meet(&self, b: &Self) -> Self {
        self.0.meet(&b.0).reduce()
    }
    fn join(&self, b: &Self) -> Self {
        self.0.join(&b.0).reduce()
    }
}

impl<T: Ord + Clone> Reduced<T> {
    /// Drop unstable intervals. The finite must-fact components and
    /// cardinalities use ordinary join. Check coverage after reduction.
    pub fn widen(&self, next: &Self) -> Self {
        let mut p = self.0.join(&next.0);
        p.ranges.0.retain(|i, r| self.0.ranges.0.get(i) == Some(r));
        p.reduce()
    }
    /// A proposal only. The solver checks seed and step closure separately.
    pub fn narrow(&self, image: &Self) -> Self {
        self.meet(image)
    }
}
