//! Common CTL model for one finite publication window.
use super::{
    Model,
    ctl::Formula::{self, *},
};
use std::collections::BTreeSet;

/// Indices refer to the input cut and its list of possible restart outcomes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Node {
    Running(usize),
    Crashed(usize),
    Recovered(usize, usize),
}
use Node::*;

/// All cuts admit a crash and repeated crashes. A failed or mixed read must
/// be supplied as an unsafe outcome, never dropped from the input.
pub struct RecoveryGraph {
    model: Model<Node>,
    property: Formula<Node>,
}
impl RecoveryGraph {
    /// Compare each observation to one complete reference version within
    /// the inclusive (confirmed, latest publishable) indices at that cut.
    /// Include the cursor and any generation identity required in T.
    /// Reject malformed bounds or a decreasing confirmation floor.
    pub fn from_versions<T: Eq>(
        cuts: &[Vec<T>],
        versions: &[T],
        bounds: &[(usize, usize)],
    ) -> Option<Self> {
        if cuts.len() != bounds.len()
            || bounds
                .iter()
                .any(|&(lo, hi)| lo > hi || hi >= versions.len())
            || bounds.windows(2).any(|w| w[0].0 > w[1].0)
        {
            return None;
        }
        Self::from_cuts(cuts, |i, value| {
            let (lo, hi) = bounds[i];
            versions[lo..=hi].contains(value)
        })
    }

    /// Cuts are in publication order. No cuts is an invalid model. A cut
    /// without a recovery edge is valid input and fails the CTL check.
    pub fn from_cuts<T>(cuts: &[Vec<T>], good: impl Fn(usize, &T) -> bool) -> Option<Self> {
        if cuts.is_empty() {
            return None;
        }
        let mut states = BTreeSet::new();
        let mut edges = Vec::new();
        let mut recovered = BTreeSet::new();
        let mut safe = BTreeSet::new();
        for (i, outcomes) in cuts.iter().enumerate() {
            states.extend([Running(i), Crashed(i)]);
            edges.extend([(Running(i), Crashed(i)), (Crashed(i), Crashed(i))]);
            if i + 1 < cuts.len() {
                edges.push((Running(i), Running(i + 1)));
            }
            for (j, value) in outcomes.iter().enumerate() {
                let node = Recovered(i, j);
                states.insert(node);
                edges.extend([(Crashed(i), node), (node, Crashed(i))]);
                recovered.insert(node);
                if good(i, value) {
                    safe.insert(node);
                }
            }
        }
        let model = Model::new(states, edges).ok()?;
        let crash = Box::new(Atom((0..cuts.len()).map(Crashed).collect()));
        let done = Box::new(Atom(recovered));
        let progress = Or(Box::new(Not(crash)), Box::new(EX(done.clone())));
        let safety = Or(Box::new(Not(done)), Box::new(Atom(safe)));
        let property = AG(Box::new(And(Box::new(progress), Box::new(safety))));
        Some(Self { model, property })
    }

    /// Evaluate AG((crash → EX recovered) ∧ (recovered → good)).
    pub fn verified(&self) -> bool {
        self.model
            .ctl(&self.property)
            .is_ok_and(|result| &result == self.model.states())
    }

    pub fn model(&self) -> &Model<Node> {
        &self.model
    }
    pub fn property(&self) -> &Formula<Node> {
        &self.property
    }
}
