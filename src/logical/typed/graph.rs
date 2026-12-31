//! An acyclic, occurrence-indexed e-graph. Each class belongs to a
//! concrete Expression::Item. Only the original typed plan executes code;
//! candidates cannot be detached and applied to another plan.
use super::{Execution, Expression, Plan, Report, collect, laws::Properties};
use crate::{
    Auto, Constraints, CostEstimate, Objective,
    egraph::{self, Error, Limits},
    rewrite::PredicateCost,
};
use std::any::TypeId;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Action {
    Written,
    DeltaMu,
    DualNu,
    SkipSort,
    SkipDistinct,
    KnownCoverage,
    FuseRestrict,
    Exchange,
    FuseMapFold,
    OrderedBlocks,
    Interleaved,
    FoldBeforeMap,
    MapBeforeFold,
    GroupBuckets,
    PhysicalJoin,
    CommuteJoin,
    PushLeft,
    PushRight,
    Reassociate,
    PushThrough(usize),
    SkipJoin,
    SkipRange,
    EmptyRange,
    SingletonGroups,
}
#[derive(Clone, Copy)]
pub(super) enum Kind {
    Source,
    Mu(bool),
    Nu,
    Filter(Option<PredicateCost>),
    Map,
    Fold,
    Group,
    Join(bool),
    Merge,
    Local(bool),
    Chain,
    AttributeFilter(usize),
    AttributeJoin,
    AttributeMap,
    ProjectLookup,
    Lookup(bool),
    Range(bool, bool),
    KeyGroups(bool),
    Sort,
    Distinct,
    Coverage,
    Certified(Option<(TypeId, TypeId, u64, u64, u64)>),
    Reduce(TypeId, bool, u64),
}
struct Node {
    action: Action,
    children: Vec<usize>,
    work: u64,
    slots: u64,
}
struct Class {
    kind: Kind,
    facts: Properties,
    nodes: Vec<Node>,
    count: usize,
}

#[doc(hidden)]
#[derive(Default)]
pub struct Builder {
    classes: Vec<Class>,
}
impl Builder {
    pub(super) fn add(&mut self, kind: Kind, facts: Properties, children: Vec<usize>) -> usize {
        self.classes.push(Class {
            kind,
            facts,
            nodes: vec![Node {
                action: Action::Written,
                children,
                work: 1,
                slots: 1,
            }],
            count: 0,
        });
        self.classes.len() - 1
    }
    fn close(&mut self, limits: Limits, n: u64) -> Result<(), Error> {
        use Action::*;
        use Kind::*;
        let mut used = self.classes.len();
        if used > limits.nodes {
            return Err(Error::NodeLimit);
        }
        if limits.rounds == 0 {
            return Err(Error::RoundLimit);
        }
        // Children are saturated first. All heads consume a written operator
        // or a pair, and alternatives point strictly to earlier classes.
        for id in 0..self.classes.len() {
            let class = &self.classes[id];
            let input = class.nodes[0].children.clone();
            let child = input.first().map(|&c| &self.classes[c]);
            let facts = child.map_or_else(Properties::default, |c| c.facts);
            let below = || child.unwrap().nodes[0].children.clone();
            let log = u64::from(n.checked_ilog2().unwrap_or(0)) + 1;
            let mut nodes = vec![];
            let mut alt = |action, children, work, slots| {
                nodes.push(Node {
                    action,
                    children,
                    work,
                    slots,
                })
            };
            let (work, slots) = match class.kind {
                Source => (0, 0),
                Nu => {
                    let work = n.saturating_mul(n);
                    alt(DualNu, vec![], work.saturating_add(n), n.saturating_mul(3));
                    (work, n.saturating_mul(2))
                }
                Mu(linear) => {
                    if linear {
                        alt(DeltaMu, vec![], n, n.saturating_mul(2));
                    }
                    (n.saturating_mul(n), n)
                }
                Sort | Distinct | Coverage => {
                    match class.kind {
                        Sort if facts.ascending => alt(SkipSort, input.clone(), 0, 0),
                        Distinct if facts.unique => alt(SkipDistinct, input.clone(), 0, 0),
                        Coverage if facts.complete => alt(KnownCoverage, vec![], 1, 0),
                        _ => {}
                    }
                    (n.saturating_mul(log), n)
                }
                Filter(b) => {
                    if let Filter(a) = child.unwrap().kind {
                        let cost = |a: Option<PredicateCost>, b: Option<PredicateCost>| {
                            let work =
                                |p: Option<PredicateCost>| u64::from(p.map_or(1, |x| x.work));
                            let remain = 1000 - u64::from(a.map_or(0, |x| x.rejects.min(1000)));
                            n.saturating_mul(work(a)).saturating_add(
                                ((u128::from(n) * u128::from(remain) / 1000) as u64)
                                    .saturating_mul(work(b)),
                            )
                        };
                        alt(FuseRestrict, below(), cost(a, b), n);
                        if a.is_some() && b.is_some() {
                            alt(Exchange, below(), cost(b, a), n);
                        }
                    }
                    (n.saturating_mul(1 + u64::from(b.map_or(1, |p| p.work))), n)
                }
                Fold => {
                    if matches!(child.unwrap().kind, Map) {
                        alt(FuseMapFold, below(), n.saturating_mul(2), 1);
                    }
                    (n, 1)
                }
                Map | AttributeMap => (n.saturating_mul(2), n),
                Group => {
                    alt(
                        GroupBuckets,
                        input.clone(),
                        n.saturating_mul(log),
                        n.saturating_mul(2),
                    );
                    (n.saturating_mul(log + 1), n.saturating_mul(3))
                }
                ProjectLookup => {
                    alt(SkipJoin, vec![below()[0]], n, n);
                    (n.saturating_mul(2), n)
                }
                Range(all, none) => {
                    if all {
                        alt(SkipRange, input.clone(), 0, n);
                    }
                    if none {
                        alt(EmptyRange, vec![], 0, 0);
                    }
                    (n, n)
                }
                Lookup(exact) => {
                    if exact {
                        alt(SkipJoin, input.clone(), n, n);
                    }
                    (n.saturating_mul(n).saturating_add(n), n.saturating_mul(2))
                }
                KeyGroups(unique) => {
                    let sort = n.saturating_mul(log);
                    if unique {
                        alt(SingletonGroups, input.clone(), sort, n);
                    }
                    (sort.saturating_add(n), n.saturating_mul(2))
                }
                AttributeJoin => (n.saturating_mul(n), n),
                AttributeFilter(depth) => {
                    if depth > limits.nodes - used {
                        return Err(Error::NodeLimit);
                    }
                    for d in 1..=depth {
                        // Approximate the remaining stages buffering unfiltered rows.
                        alt(
                            PushThrough(d),
                            input.clone(),
                            n,
                            n.saturating_mul((depth - d + 1) as u64),
                        );
                    }
                    (n, n.saturating_mul((depth + 1) as u64))
                }
                Local(left) => {
                    let pairs = n.saturating_mul(n);
                    alt(
                        if left { PushLeft } else { PushRight },
                        below(),
                        n.saturating_add(pairs / 2),
                        n,
                    );
                    (pairs, n)
                }
                Chain => {
                    let pairs = n.saturating_mul(n);
                    let mut abc = below();
                    abc.push(input[1]);
                    alt(
                        Reassociate,
                        abc,
                        pairs.saturating_mul(2),
                        n.saturating_mul(2),
                    );
                    (pairs, n)
                }
                Merge => (n.saturating_mul(2), n.saturating_mul(2)),
                Join(ordered) => {
                    let pairs = n.saturating_mul(n);
                    alt(
                        CommuteJoin,
                        input.clone(),
                        pairs.saturating_add(n),
                        n.saturating_mul(2),
                    );
                    if ordered {
                        alt(
                            PhysicalJoin,
                            input.clone(),
                            n.saturating_mul(log + 1),
                            n.saturating_mul(2),
                        );
                    }
                    (pairs, n)
                }
                Certified(h) => {
                    if let (Some((src, _, _, tw, mw)), Reduce(op, ..)) = (h, child.unwrap().kind)
                        && src == op
                    {
                        alt(
                            MapBeforeFold,
                            below(),
                            n.saturating_mul(tw.saturating_add(mw)),
                            n,
                        );
                    }
                    (n.saturating_mul(h.map_or(1, |h| h.4)), n)
                }
                Reduce(op, comm, w) => {
                    let total = n.saturating_mul(w);
                    alt(
                        if comm { Interleaved } else { OrderedBlocks },
                        input.clone(),
                        total.saturating_add(w),
                        n,
                    );
                    if let Certified(Some((_, dst, sw, _, mw))) = child.unwrap().kind
                        && dst == op
                    {
                        alt(
                            FoldBeforeMap,
                            below(),
                            n.saturating_mul(sw).saturating_add(mw),
                            n,
                        );
                    }
                    (total, n)
                }
            };
            used = used.checked_add(nodes.len()).ok_or(Error::NodeLimit)?;
            if used > limits.nodes {
                return Err(Error::NodeLimit);
            }
            nodes.insert(
                0,
                Node {
                    action: Written,
                    children: input,
                    work,
                    slots,
                },
            );
            let mut count = 0usize;
            for node in &nodes {
                let mut size = 1usize;
                for &c in &node.children {
                    size = size
                        .checked_mul(self.classes[c].count)
                        .ok_or(Error::ExpressionLimit)?;
                }
                count = count.checked_add(size).ok_or(Error::ExpressionLimit)?;
                if count > limits.expressions {
                    return Err(Error::ExpressionLimit);
                }
            }
            self.classes[id].nodes = nodes;
            self.classes[id].count = count;
        }
        Ok(())
    }
    fn decode(&self, id: usize, mut i: usize, code: &mut Vec<Action>) -> CostEstimate {
        let class = &self.classes[id];
        for node in &class.nodes {
            let size = node
                .children
                .iter()
                .map(|&c| self.classes[c].count)
                .product::<usize>();
            if i >= size {
                i -= size;
                continue;
            }
            if !matches!(class.kind, Kind::Source) {
                code.push(node.action);
            }
            let mut total = CostEstimate::memory(node.work, node.slots, node.work);
            for &c in &node.children {
                let len = self.classes[c].count;
                let sub = self.decode(c, i % len, code);
                i /= len;
                total.resources = total.resources.saturating_add(sub.resources);
                total.latency_units = total.latency_units.saturating_add(sub.latency_units);
            }
            return total;
        }
        unreachable!("checked candidate index")
    }
}

pub struct TypedGraph<'a, E> {
    plan: &'a Plan<E>,
    graph: Builder,
    root: usize,
}
pub struct Candidate<'a, E> {
    plan: &'a Plan<E>,
    code: Vec<Action>,
    cost: CostEstimate,
}
impl<E> Clone for Candidate<'_, E> {
    fn clone(&self) -> Self {
        Self {
            plan: self.plan,
            code: self.code.clone(),
            cost: self.cost,
        }
    }
}
impl<E: Expression> Candidate<'_, E> {
    pub fn actions(&self) -> &[Action] {
        &self.code
    }
    pub fn estimate(&self) -> CostEstimate {
        self.cost
    }
    pub fn execute(&self) -> Vec<E::Item> {
        self.execute_with_trace().0
    }
    pub fn execute_with_trace(&self) -> (Vec<E::Item>, Report) {
        let mut run = Execution {
            optimized: false,
            script: Some(self.code.clone().into_iter()),
            report: Report::default(),
        };
        let result = collect(&self.plan.0, &mut run);
        assert_eq!(run.script.unwrap().len(), 0);
        (result, run.report)
    }
}
impl Auto {
    /// Derive alternatives without running any query callbacks. Rows is a
    /// per-stage cardinality hint, not a bound on actual results.
    pub fn saturate_typed<E: Expression>(
        self,
        plan: &Plan<E>,
        rows: u64,
        limits: Limits,
    ) -> Result<TypedGraph<'_, E>, Error> {
        let mut graph = Builder::default();
        let root = plan.0.describe(&mut graph);
        graph.close(limits, rows)?;
        Ok(TypedGraph { plan, root, graph })
    }
}
impl<'a, E: Expression> TypedGraph<'a, E> {
    pub fn rules(&self) -> impl Iterator<Item = Action> + '_ {
        self.graph
            .classes
            .iter()
            .flat_map(|c| c.nodes.iter().skip(1).map(|n| n.action))
    }
    pub fn visit(&self, mut emit: impl FnMut(&Candidate<'a, E>)) -> usize {
        let count = self.graph.classes[self.root].count;
        for i in 0..count {
            let mut code = vec![];
            let cost = self.graph.decode(self.root, i, &mut code);
            emit(&Candidate {
                plan: self.plan,
                code,
                cost,
            });
        }
        count
    }
    pub fn extract(
        &self,
        objective: Objective,
        limits: Constraints,
    ) -> Result<egraph::Plan<Candidate<'a, E>>, Error> {
        self.extract_with(objective, limits, Candidate::estimate)
    }
    pub fn extract_with(
        &self,
        objective: Objective,
        limits: Constraints,
        estimate: impl Fn(&Candidate<'a, E>) -> CostEstimate,
    ) -> Result<egraph::Plan<Candidate<'a, E>>, Error> {
        egraph::extract_plans(objective, limits, estimate, self)
    }
}
impl<'a, E: Expression> egraph::Candidates<Candidate<'a, E>> for TypedGraph<'a, E> {
    fn enumerate(&self, emit: impl FnMut(&Candidate<'a, E>)) -> Result<usize, Error> {
        Ok(self.visit(emit))
    }
}
