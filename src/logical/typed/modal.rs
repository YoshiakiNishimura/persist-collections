//! Positive modal fixed-point expressions over a finite transition system.
//! All sets denote states satisfying the expression, not paths.
use super::{
    Expression, Plan, mu, nu,
    recursion::{Rule, SeedOutsideDomain, variable},
};
use std::collections::{BTreeMap, BTreeSet};

pub mod ctl;
pub mod recovery;

type Set<A> = BTreeSet<A>;

/// A closed, finite transition relation. Duplicate edges have no effect.
pub struct Model<A> {
    states: Set<A>,
    predecessors: BTreeMap<A, Set<A>>,
    enabled: Set<A>,
}

impl<A: Ord + Clone> Model<A> {
    /// Every edge endpoint must belong to the universe.
    pub fn new(
        states: Set<A>,
        edges: impl IntoIterator<Item = (A, A)>,
    ) -> Result<Self, OutsideModel> {
        let mut predecessors = BTreeMap::<A, Set<A>>::new();
        let mut enabled = Set::new();
        for (x, y) in edges {
            if !states.contains(&x) || !states.contains(&y) {
                return Err(OutsideModel);
            }
            enabled.insert(x.clone());
            predecessors.entry(y).or_default().insert(x);
        }
        Ok(Self {
            states,
            predecessors,
            enabled,
        })
    }
    pub fn states(&self) -> &Set<A> {
        &self.states
    }
    /// ◇X. Some successor satisfies X.
    pub fn diamond(&self) -> Rule<A, A, impl Fn(&Set<A>) -> Set<A> + '_> {
        variable().expand(|y| {
            self.predecessors
                .get(&y)
                .into_iter()
                .flatten()
                .cloned()
                .collect()
        })
    }
    /// □X = ¬◇¬X. True at sinks. Dualization disables delta evaluation.
    pub fn box_all(&self) -> Rule<A, A, impl Fn(&Set<A>) -> Set<A> + '_> {
        self.diamond().dual(self.states.clone())
    }
    /// EF P = μX. P ∪ ◇X.
    pub fn reachable(
        &self,
        goal: Set<A>,
    ) -> Result<Plan<impl Expression<Item = A> + '_>, OutsideModel> {
        Ok(mu(self.states.clone(), goal, self.diamond())?)
    }
    /// AG P = νX. P ∩ □X.
    pub fn safe(&self, good: Set<A>) -> Result<Plan<impl Expression<Item = A> + '_>, OutsideModel> {
        self.validate(&good)?;
        Ok(nu(
            self.states.clone(),
            self.box_all().restrict(move |v| good.contains(v)),
        ))
    }
    /// AF P on maximal paths. An unlabelled dead end is a failure.
    pub fn live(&self, goal: Set<A>) -> Result<Plan<impl Expression<Item = A> + '_>, OutsideModel> {
        Ok(mu(
            self.states.clone(),
            goal,
            self.box_all().restrict(|v| self.enabled.contains(v)),
        )?)
    }
    /// Existential Büchi fairness: νZ. μY. (P ∩ ◇Z) ∪ ◇Y.
    pub fn fair(
        &self,
        accepting: Set<A>,
    ) -> Result<Plan<impl Expression<Item = A> + '_>, OutsideModel> {
        self.validate(&accepting)?;
        let body = self
            .diamond()
            .restrict(move |v| accepting.contains(v))
            .least(self.states.clone(), self.diamond());
        Ok(nu(self.states.clone(), body))
    }
    fn validate(&self, p: &Set<A>) -> Result<(), OutsideModel> {
        if p.is_subset(&self.states) {
            Ok(())
        } else {
            Err(OutsideModel)
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct OutsideModel;
impl From<SeedOutsideDomain> for OutsideModel {
    fn from(_: SeedOutsideDomain) -> Self {
        Self
    }
}
impl std::fmt::Display for OutsideModel {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("edge endpoint or proposition outside the model")
    }
}
impl std::error::Error for OutsideModel {}
