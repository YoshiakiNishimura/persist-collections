//! Interned e-graphs. See logical::relational for multi-input plans.
//! Predicate occurrence IDs are positions in the original query. Every
//! Rows class is canonical by subset, so congruence needs no union-find.
use crate::{
    Auto, Constraints, CostEstimate, Objective, fold, map,
    rewrite::{PredicateCost, mapped_step},
};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Rule {
    JoinCommute,
    JoinAssociate,
    PushDown,
    GroupFold,
    FuseProject,
    Exchange,
    FuseRestrict,
    FuseMapFold,
}
pub type RuleSet = BTreeSet<Rule>;
pub fn all_rules() -> RuleSet {
    [
        Rule::Exchange,
        Rule::FuseRestrict,
        Rule::FuseMapFold,
        Rule::JoinCommute,
        Rule::JoinAssociate,
        Rule::PushDown,
        Rule::GroupFold,
        Rule::FuseProject,
    ]
    .into()
}

#[derive(Clone, Copy, Debug)]
pub enum Test {
    /// Preserve relative order with every other test.
    Ordered(PredicateCost),
    /// Pure, independent and defined even for previously rejected rows.
    Independent(PredicateCost),
}
impl Test {
    fn cost(self) -> PredicateCost {
        match self {
            Self::Ordered(c) | Self::Independent(c) => c,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub nodes: usize,
    pub rounds: usize,
    pub expressions: usize,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            nodes: 8192,
            rounds: 64,
            expressions: 100_000,
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    TooManyTests,
    TooManyInputs,
    NodeLimit,
    RoundLimit,
    ExpressionLimit,
    Infeasible,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Class {
    Rows(u64),
    Mapped,
    Result,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Node {
    Source,
    Restrict(u64, Vec<usize>),
    Map(u64),
    Fold,
    MapFold(u64),
}
#[derive(Default)]
struct ClassNodes {
    // Insertion order preserves the original plan on ties.
    nodes: Vec<Node>,
    seen: BTreeSet<Node>,
}
pub struct EGraph {
    classes: BTreeMap<Class, ClassNodes>,
    tests: Vec<Test>,
    limits: Limits,
    nodes: usize,
    rounds: usize,
}

impl Auto {
    /// Seed written order, then close the enabled rule set to a fixed point.
    /// Each test estimates rejects per 1000 input rows for the default model.
    pub fn saturate(
        self,
        tests: &[Test],
        rules: &RuleSet,
        limits: Limits,
    ) -> Result<EGraph, Error> {
        if tests.len() > 64 {
            return Err(Error::TooManyTests);
        }
        let mut g = EGraph {
            classes: BTreeMap::new(),
            tests: tests.to_vec(),
            limits,
            nodes: 0,
            rounds: 0,
        };
        g.add(Class::Rows(0), Node::Source)?;
        let mut mask = 0;
        for i in 0..tests.len() {
            let next = mask | (1u64 << i);
            g.add(Class::Rows(next), Node::Restrict(mask, vec![i]))?;
            mask = next;
        }
        g.add(Class::Mapped, Node::Map(mask))?;
        g.add(Class::Result, Node::Fold)?;
        if rules.contains(&Rule::FuseMapFold) {
            g.add(Class::Result, Node::MapFold(mask))?;
        }
        loop {
            if g.rounds >= limits.rounds {
                return Err(Error::RoundLimit);
            }
            g.rounds += 1;
            let before = g.nodes;
            g.expand(rules)?;
            if g.nodes == before {
                return Ok(g);
            }
        }
    }
}

impl EGraph {
    pub fn node_count(&self) -> usize {
        self.nodes
    }
    pub fn class_count(&self) -> usize {
        self.classes.len()
    }
    pub fn rounds(&self) -> usize {
        self.rounds
    }
    fn add(&mut self, class: Class, node: Node) -> Result<(), Error> {
        let entries = self.classes.entry(class).or_default();
        if entries.seen.insert(node.clone()) {
            if self.nodes >= self.limits.nodes {
                return Err(Error::NodeLimit);
            }
            self.nodes += 1;
            entries.nodes.push(node);
        }
        Ok(())
    }
    fn expand(&mut self, rules: &RuleSet) -> Result<(), Error> {
        let classes: Vec<_> = self.classes.keys().copied().collect();
        for class in classes {
            for i in 0..self.classes[&class].nodes.len() {
                let Node::Restrict(mid, outer) = self.classes[&class].nodes[i].clone() else {
                    continue;
                };
                let child = Class::Rows(mid);
                for j in 0..self.classes[&child].nodes.len() {
                    let Node::Restrict(base, mut inner) = self.classes[&child].nodes[j].clone()
                    else {
                        continue;
                    };
                    if rules.contains(&Rule::Exchange)
                        && inner.len() == 1
                        && outer.len() == 1
                        && [inner[0], outer[0]]
                            .iter()
                            .all(|&k| matches!(self.tests[k], Test::Independent(_)))
                    {
                        let swapped = base | (1u64 << outer[0]);
                        self.add(Class::Rows(swapped), Node::Restrict(base, outer.clone()))?;
                        self.add(class, Node::Restrict(swapped, inner.clone()))?;
                    }
                    if rules.contains(&Rule::FuseRestrict) {
                        inner.extend_from_slice(&outer);
                        self.add(class, Node::Restrict(base, inner))?;
                    }
                }
            }
        }
        Ok(())
    }

    /// Enumerate complete expressions in stable order. Do not prune a child
    /// using its local score: memory, thresholds and selectivity are contextual.
    pub fn visit(&self, mut emit: impl FnMut(&Expression)) -> Result<usize, Error> {
        let mut count = 0;
        let mut stack = Vec::new();
        self.walk(Class::Result, false, &mut stack, &mut |expr| {
            if count == self.limits.expressions {
                return Err(Error::ExpressionLimit);
            }
            count += 1;
            emit(expr);
            Ok(())
        })?;
        Ok(count)
    }
    fn walk<'a>(
        &'a self,
        class: Class,
        fused: bool,
        stack: &mut Vec<&'a [usize]>,
        emit: &mut impl FnMut(&Expression) -> Result<(), Error>,
    ) -> Result<(), Error> {
        for node in &self.classes[&class].nodes {
            match node {
                Node::Source => emit(&Expression {
                    groups: stack.iter().rev().map(|ids| ids.to_vec()).collect(),
                    fused,
                })?,
                Node::Restrict(child, ids) => {
                    stack.push(ids);
                    self.walk(Class::Rows(*child), fused, stack, emit)?;
                    stack.pop();
                }
                Node::Map(mask) => self.walk(Class::Rows(*mask), false, stack, emit)?,
                Node::Fold => self.walk(Class::Mapped, false, stack, emit)?,
                Node::MapFold(mask) => self.walk(Class::Rows(*mask), true, stack, emit)?,
            }
        }
        Ok(())
    }

    pub fn extract(
        &self,
        rows: u64,
        objective: Objective,
        limits: Constraints,
    ) -> Result<Plan, Error> {
        self.extract_with(objective, limits, |e| self.estimate(e, rows))
    }
    pub fn extract_with(
        &self,
        objective: Objective,
        limits: Constraints,
        estimate: impl Fn(&Expression) -> CostEstimate,
    ) -> Result<Plan, Error> {
        extract_plans(objective, limits, estimate, self)
    }
    fn estimate(&self, expr: &Expression, rows: u64) -> CostEstimate {
        let mut n = rows;
        let mut work = 0u64;
        for group in &expr.groups {
            work = work.saturating_add(n);
            for &i in group {
                let hint = self.tests[i].cost();
                work = work.saturating_add(n.saturating_mul(hint.work.into()));
                let rejected = (u128::from(n) * u128::from(hint.rejects.min(1000)) / 1000) as u64;
                n -= rejected;
            }
        }
        let buffer = if expr.fused { 0 } else { n };
        let startup = work.saturating_add(buffer).saturating_add(n.min(1));
        CostEstimate::memory(
            work.saturating_add(n.saturating_mul(2))
                .saturating_add(buffer),
            rows.saturating_add(buffer),
            startup,
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Expression {
    groups: Vec<Vec<usize>>,
    fused: bool,
}
impl Expression {
    pub fn groups(&self) -> &[Vec<usize>] {
        &self.groups
    }
    pub fn fused(&self) -> bool {
        self.fused
    }
    /// Use the same input, test IDs and pure functions for every alternative.
    pub fn execute<'a, T, U, A>(
        &self,
        rows: &'a [T],
        test: impl Fn(usize, &T) -> bool,
        project: impl Fn(&'a T) -> U,
        init: A,
        step: impl Fn(A, U) -> A,
    ) -> A {
        let mut selected: Vec<_> = rows.iter().collect();
        for group in &self.groups {
            selected.retain(|x| group.iter().all(|&id| test(id, x)));
        }
        if self.fused {
            fold(selected, init, mapped_step(project, step))
        } else {
            let projected: Vec<_> = map(selected, project).collect();
            fold(projected, init, step)
        }
    }
}

#[derive(Debug, Clone)]
pub struct Plan<E = Expression> {
    pub expression: E,
    pub cost: CostEstimate,
    pub score: u64,
    pub evaluated: usize,
}

pub(crate) trait Candidates<E> {
    fn enumerate(&self, emit: impl FnMut(&E)) -> Result<usize, Error>;
}
impl Candidates<Expression> for EGraph {
    fn enumerate(&self, emit: impl FnMut(&Expression)) -> Result<usize, Error> {
        self.visit(emit)
    }
}

/// Stable whole-expression extraction shared by both e-graph languages.
pub(crate) fn extract_plans<E: Clone>(
    objective: Objective,
    limits: Constraints,
    estimate: impl Fn(&E) -> CostEstimate,
    graph: &impl Candidates<E>,
) -> Result<Plan<E>, Error> {
    let mut best: Option<Plan<E>> = None;
    let evaluated = graph.enumerate(|expr| {
        let cost = estimate(expr);
        if !limits.allows(cost) {
            return;
        }
        let score = objective.score(cost);
        if best.as_ref().is_none_or(|p| score < p.score) {
            best = Some(Plan {
                expression: expr.clone(),
                cost,
                score,
                evaluated: 0,
            });
        }
    })?;
    let mut plan = best.ok_or(Error::Infeasible)?;
    plan.evaluated = evaluated;
    Ok(plan)
}
