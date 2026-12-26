//! Pure abstract execution. Operators consume facts, never rows or callbacks.
//! A state is interpreted relative to a fixed schema and catalog snapshot.
use super::*;

/// Precision is subset inclusion over {zero, one, many}. BOTTOM has no
/// concrete executions. EMPTY describes a reachable empty list.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cardinality(u8);
impl Cardinality {
    pub const BOTTOM: Self = Self(0);
    pub const EMPTY: Self = Self(1);
    pub const ONE: Self = Self(2);
    pub const MANY: Self = Self(4);
    pub const TOP: Self = Self(7);
    pub const AT_MOST_ONE: Self = Self(3);
    pub fn of(n: usize) -> Self {
        match n {
            0 => Self::EMPTY,
            1 => Self::ONE,
            _ => Self::MANY,
        }
    }
    pub fn join(self, r: Self) -> Self {
        Self(self.0 | r.0)
    }
    pub fn meet(self, r: Self) -> Self {
        Self(self.0 & r.0)
    }
    pub fn refines(self, r: Self) -> bool {
        self.meet(r) == self
    }
    pub fn allows(self, n: usize) -> bool {
        Self::of(n).refines(self)
    }
    pub fn filtered(self) -> Self {
        if self.allows(2) {
            Self::TOP
        } else if self.allows(1) {
            Self::AT_MOST_ONE
        } else {
            self
        }
    }
    pub fn paired(self, r: Self) -> Self {
        if self == Self::BOTTOM || r == Self::BOTTOM {
            Self::BOTTOM
        } else if self == Self::EMPTY || r == Self::EMPTY {
            Self::EMPTY
        } else if self.refines(Self::AT_MOST_ONE) && r.refines(Self::AT_MOST_ONE) {
            Self::AT_MOST_ONE
        } else {
            Self::TOP
        }
    }
    pub fn grouped(self) -> Self {
        if self.allows(2) {
            self.join(Self::ONE)
        } else {
            self
        }
    }
    pub fn folded(self) -> Self {
        if self == Self::BOTTOM {
            self
        } else {
            Self::ONE
        }
    }
}

/// Statically dispatched composition. The codomain of one stage is the
/// domain of the next; both branches of a binary input may be analyzed.
pub trait Transfer<I, O>: Sized {
    fn run(&self, input: I) -> Result<O, SchemaError>;
    fn then<P>(self, next: impl Transfer<O, P>) -> impl Transfer<I, P> {
        move |x| next.run(self.run(x)?)
    }
    fn pair<J, P>(self, right: impl Transfer<J, P>) -> impl Transfer<(I, J), (O, P)> {
        move |(x, y)| Ok((self.run(x)?, right.run(y)?))
    }
}
impl<I, O, F: Fn(I) -> Result<O, SchemaError>> Transfer<I, O> for F {
    fn run(&self, input: I) -> Result<O, SchemaError> {
        self(input)
    }
}
pub fn identity<T>() -> impl Transfer<T, T> {
    Ok
}
pub fn restrict<T: Ord + Clone>() -> impl Transfer<Inferred<T>, Inferred<T>> {
    |mut a: Inferred<T>| {
        a.card = a.cardinality().filtered();
        Ok(a.normalize())
    }
}
pub fn range<T: Ord + Clone>(i: usize, l: T, h: T) -> impl Transfer<Inferred<T>, Inferred<T>> {
    move |mut a: Inferred<T>| {
        let id = a.id(i)?;
        if !a.ranges[id]
            .as_ref()
            .is_some_and(|(x, y)| l <= *x && *y <= h)
        {
            a.card = a.cardinality().filtered()
        }
        a.tighten(id, l.clone(), h.clone());
        Ok(a.normalize())
    }
}
pub fn map<T: Ord + Clone>(
    fs: &[Scalar<'_, T>],
) -> impl Transfer<Inferred<T>, Inferred<T>> + use<T> {
    let fields: Vec<_> = fs.iter().map(|f| (f.direct, f.support.clone())).collect();
    move |mut a: Inferred<T>| {
        let mut cols = vec![];
        for (direct, support) in &fields {
            let deps = support
                .iter()
                .map(|&i| a.id(i))
                .collect::<Result<Support, _>>()?;
            cols.push(if let Some(i) = direct {
                a.id(*i)?
            } else {
                let id = a.fresh();
                a.reads.insert(Reads {
                    inputs: deps,
                    output: id,
                });
                id
            })
        }
        a.cols = cols;
        Ok(a.normalize())
    }
}
type Inputs<T> = (Inferred<T>, Inferred<T>);
pub fn join<T: Ord + Clone>(
    left: &[usize],
    right: &[usize],
) -> impl Transfer<Inputs<T>, Inferred<T>> + use<T> {
    let (left, right) = (left.to_vec(), right.to_vec());
    move |(mut a, b): Inputs<T>| {
        if left.len() != right.len() {
            return Err(SchemaError::KeyArity);
        }
        let l = a.ids(&left)?;
        let r = b.ids(&right)?;
        let n = a.ranges.len();
        a.card = a.cardinality().paired(b.cardinality());
        a.merge(&b);
        // Only pointwise equalities survive row selection. Arbitrary
        // cross-table inclusions remain in the validated catalog.
        let eq: Vec<_> = l.into_iter().zip(r.into_iter().map(|i| i + n)).collect();
        for &(x, y) in &eq {
            a.determine([x].into(), [y].into());
            a.determine([y].into(), [x].into());
        }
        a.links
            .insert(Inclusion(eq.iter().map(|&(x, y)| (y, x)).collect()));
        a.links.insert(Inclusion(eq));
        Ok(a.normalize())
    }
}
pub fn distinct<T: Ord + Clone>() -> impl Transfer<Inferred<T>, Inferred<T>> {
    |mut a: Inferred<T>| {
        if !a.unique(&a.cols) {
            a.card = a.cardinality().grouped()
        }
        a.add_key(a.cols.iter().copied().collect());
        Ok(a.normalize())
    }
}
pub fn group_by<T: Ord + Clone>(
    cols: &[usize],
) -> impl Transfer<Inferred<T>, Inferred<T>> + use<T> {
    let cols = cols.to_vec();
    move |mut a: Inferred<T>| {
        let keys = a.ids(&cols)?;
        a.card = if a.unique(&keys) {
            a.cardinality()
        } else {
            a.cardinality().grouped()
        };
        a.cols = keys.clone();
        let id = a.fresh();
        a.cols.push(id);
        a.keys.clear();
        a.add_key(keys.into_iter().collect());
        Ok(a.normalize())
    }
}
pub fn fold<T: Ord + Clone>() -> impl Transfer<Inferred<T>, Inferred<T>> {
    |a: Inferred<T>| {
        let mut result = Inferred::unknown(1);
        result.card = a.cardinality().folded();
        result.add_key(Support::new());
        Ok(result.normalize())
    }
}
