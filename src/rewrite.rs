//! Local, statically dispatched rewrites. Swapping predicates requires
//! independent, total, deterministic tests without observable side effects.

/// Relative work per test and expected rejections per common sample size.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PredicateCost {
    pub work: u32,
    pub rejects: u32,
}

#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
pub enum Order {
    #[default]
    Written,
    Independent(PredicateCost, PredicateCost),
}

impl Order {
    /// Compare expected short-circuit work without division. Keep ties stable.
    pub fn swaps(self) -> bool {
        match self {
            Self::Written => false,
            Self::Independent(a, b) => {
                u64::from(b.work) * u64::from(a.rejects) < u64::from(a.work) * u64::from(b.rejects)
            }
        }
    }
}

/// Fuse two restrictions. Use Written if the first guards the second.
pub fn conjunction<T: ?Sized>(
    first: impl Fn(&T) -> bool,
    second: impl Fn(&T) -> bool,
    order: Order,
) -> impl Fn(&T) -> bool {
    let swap = order.swaps();
    move |x| {
        if swap {
            return second(x) && first(x);
        }
        first(x) && second(x)
    }
}

/// Fuse a projection into an ordered left fold without reassociating it.
pub fn mapped_step<A, T, U>(
    project: impl Fn(T) -> U,
    step: impl Fn(A, U) -> A,
) -> impl Fn(A, T) -> A {
    move |a, x| step(a, project(x))
}
