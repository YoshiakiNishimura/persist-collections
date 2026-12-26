//! Computation tree logic over maximal paths. Next uses only actual edges.
//! Until is strong. A finite path may witness EG if it ends at a sink.
use super::{Expression, Model, OutsideModel, Plan, Set, mu, nu};

/// State formulas. Boolean complement is relative to the model universe.
/// Until arguments are (guard, goal). The guard need not hold at the goal.
#[derive(Clone, Debug)]
pub enum Formula<A> {
    Atom(Set<A>),
    Not(Box<Self>),
    And(Box<Self>, Box<Self>),
    Or(Box<Self>, Box<Self>),
    EX(Box<Self>),
    AX(Box<Self>),
    EF(Box<Self>),
    AF(Box<Self>),
    EG(Box<Self>),
    AG(Box<Self>),
    EU(Box<Self>, Box<Self>),
    AU(Box<Self>, Box<Self>),
}

impl<A: Ord + Clone> Model<A> {
    /// Evaluate inside out, materializing one satisfaction set per subformula.
    pub fn ctl(&self, formula: &Formula<A>) -> Result<Set<A>, OutsideModel> {
        use Formula::*;
        let eval = |f: &Formula<A>| self.ctl(f);
        Ok(match formula {
            Atom(p) => {
                self.validate(p)?;
                p.clone()
            }
            Not(p) => &self.states - &eval(p)?,
            And(p, q) => &eval(p)? & &eval(q)?,
            Or(p, q) => &eval(p)? | &eval(q)?,
            EX(p) => self.diamond().apply(&eval(p)?),
            AX(p) => self.box_all().apply(&eval(p)?),
            EF(p) => self.reachable(eval(p)?)?.execute().into_iter().collect(),
            AF(p) => self.live(eval(p)?)?.execute().into_iter().collect(),
            AG(p) => self.safe(eval(p)?)?.execute().into_iter().collect(),
            EG(p) => self.eg(eval(p)?)?.execute().into_iter().collect(),
            EU(p, q) => self.eu(eval(p)?, eval(q)?)?.execute().into_iter().collect(),
            AU(p, q) => self.au(eval(p)?, eval(q)?)?.execute().into_iter().collect(),
        })
    }
    /// νX. P ∩ (dead ∪ ◇X), using the dual of enabled ∩ □.
    pub fn eg(&self, p: Set<A>) -> Result<Plan<impl Expression<Item = A> + '_>, OutsideModel> {
        self.validate(&p)?;
        let step = self
            .box_all()
            .restrict(|x| self.enabled.contains(x))
            .dual(self.states.clone());
        Ok(nu(
            self.states.clone(),
            step.restrict(move |x| p.contains(x)),
        ))
    }
    /// μX. Q ∪ (P ∩ ◇X).
    pub fn eu(
        &self,
        p: Set<A>,
        q: Set<A>,
    ) -> Result<Plan<impl Expression<Item = A> + '_>, OutsideModel> {
        self.validate(&p)?;
        Ok(mu(
            self.states.clone(),
            q,
            self.diamond().restrict(move |x| p.contains(x)),
        )?)
    }
    /// μX. Q ∪ (P ∩ enabled ∩ □X).
    pub fn au(
        &self,
        p: Set<A>,
        q: Set<A>,
    ) -> Result<Plan<impl Expression<Item = A> + '_>, OutsideModel> {
        self.validate(&p)?;
        Ok(mu(
            self.states.clone(),
            q,
            self.box_all()
                .restrict(move |x| self.enabled.contains(x) && p.contains(x)),
        )?)
    }
}
