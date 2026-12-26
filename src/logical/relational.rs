//! Equality saturation of validated LogicalPlan trees. Join classes are
//! local to one region: a subset never aliases a different edge/schema set.
use super::{Aggregate, Column, LogicalPlan, Node, Row, Test};
use crate::{
    Auto, Constraints, CostEstimate, JoinGraph, JoinTree, Objective,
    egraph::{Error, Limits, Rule, RuleSet},
    group_by,
};
use std::{collections::BTreeMap, sync::Arc};

type Id = usize;
#[derive(Clone, Debug)]
struct Region {
    widths: Vec<usize>,
    edges: Vec<(usize, usize)>,
}
#[derive(Clone, Debug)]
enum Op {
    Source(Arc<[Row]>),
    Filter(Vec<Test>),
    Project(Vec<Column>),
    Reduce(Option<usize>, Aggregate),
    Accumulate(Option<usize>, Aggregate, Option<Vec<Column>>),
    Region(Arc<Region>),
    Slot(usize),
    Pair,
}
struct Alternative {
    op: Op,
    children: Vec<Id>,
}
pub struct RelationalGraph {
    classes: Vec<Vec<Alternative>>,
    root: Id,
    limits: Limits,
    nodes: usize,
    rules: RuleSet,
    memo: Vec<(LogicalPlan, Id)>,
}

impl Auto {
    /// Saturate inner equijoin regions and add directed alternatives for
    /// predicates, projections and aggregates. Input slots are occurrences,
    /// even when two branches refer to the same source.
    pub fn saturate_relational(
        self,
        q: &LogicalPlan,
        rules: &RuleSet,
        limits: Limits,
    ) -> Result<RelationalGraph, Error> {
        let mut g = RelationalGraph {
            classes: vec![],
            root: 0,
            limits,
            nodes: 0,
            rules: rules.clone(),
            memo: vec![],
        };
        g.root = g.lower(q)?;
        g.memo = Vec::new();
        Ok(g)
    }
}

impl RelationalGraph {
    pub fn node_count(&self) -> usize {
        self.nodes
    }
    pub fn class_count(&self) -> usize {
        self.classes.len()
    }
    fn class(&mut self) -> Id {
        self.classes.push(vec![]);
        self.classes.len() - 1
    }
    fn add(&mut self, id: Id, op: Op, children: Vec<Id>) -> Result<(), Error> {
        if self.nodes >= self.limits.nodes {
            return Err(Error::NodeLimit);
        }
        self.nodes += 1;
        self.classes[id].push(Alternative { op, children });
        Ok(())
    }
    fn lower(&mut self, q: &LogicalPlan) -> Result<Id, Error> {
        if let Some((_, id)) = self.memo.iter().find(|(plan, _)| plan == q) {
            return Ok(*id);
        }
        let id = self.class();
        self.emit(id, q)?;
        self.memo.push((q.clone(), id));
        Ok(id)
    }
    fn projections(&self, c: Id) -> Vec<(Id, Vec<Column>)> {
        self.classes[c]
            .iter()
            .filter_map(|alt| match &alt.op {
                Op::Project(cols) => Some((alt.children[0], cols.clone())),
                _ => None,
            })
            .collect()
    }
    fn emit(&mut self, id: Id, q: &LogicalPlan) -> Result<(), Error> {
        match &q.node {
            Node::Source(rows) => self.add(id, Op::Source(rows.clone()), vec![])?,
            Node::Map(child, cols) => {
                let c = self.lower(child)?;
                self.add(id, Op::Project(cols.clone()), vec![c])?;
                if self.rules.contains(&Rule::FuseProject) {
                    for (input, prev) in self.projections(c) {
                        let fused = cols.iter().map(|col| col.through(&prev)).collect();
                        self.add(id, Op::Project(fused), vec![input])?;
                    }
                }
            }
            Node::Restrict(child, ps) => {
                let c = self.lower(child)?;
                self.add(id, Op::Filter(ps.clone()), vec![c])?;
                if let Node::Restrict(base, prev) = &child.node
                    && self.rules.contains(&Rule::FuseRestrict)
                {
                    let merged = prev.iter().chain(ps).copied().collect();
                    self.emit(
                        id,
                        &LogicalPlan {
                            width: q.width,
                            node: Node::Restrict(base.clone(), merged),
                        },
                    )?;
                }
                if self.rules.contains(&Rule::PushDown) {
                    // Move one layer at a time. No upward rule, so each
                    // recursive expansion decreases predicate depth to leaves.
                    if let Some(pushed) = push_layer(child, ps) {
                        self.emit(id, &pushed)?;
                    }
                }
            }
            Node::Fold(child, key, agg) => {
                let c = self.lower(child)?;
                self.add(id, Op::Reduce(*key, *agg), vec![c])?;
                let stream = self.rules.contains(&Rule::GroupFold);
                if stream {
                    self.add(id, Op::Accumulate(*key, *agg, None), vec![c])?;
                }
                if self.rules.contains(&Rule::FuseMapFold) && (key.is_none() || stream) {
                    for (input, cols) in self.projections(c) {
                        self.add(id, Op::Accumulate(*key, *agg, Some(cols)), vec![input])?;
                    }
                }
            }
            Node::Join(..) => {
                let (mut inputs, mut edges) = (vec![], vec![]);
                q.flatten(0, &mut inputs, &mut edges);
                if inputs.len() > 10 {
                    return Err(Error::TooManyInputs);
                }
                let widths = inputs.iter().map(|x| x.width).collect();
                let mut splits = Splits::default();
                let root = splits.seed(q, &mut 0);
                splits.close(&self.rules, self.limits, self.nodes)?;
                let mut ids = BTreeMap::new();
                for (i, child) in inputs.into_iter().enumerate() {
                    let input = self.lower(child)?;
                    let slot = self.class();
                    self.add(slot, Op::Slot(i), vec![input])?;
                    ids.insert(1usize << i, slot);
                }
                // Strict subsets have smaller masks, so children are ready.
                for (mask, pairs) in splits.0 {
                    let parent = self.class();
                    for (l, r) in pairs {
                        self.add(parent, Op::Pair, vec![ids[&l], ids[&r]])?;
                    }
                    ids.insert(mask, parent);
                }
                self.add(
                    id,
                    Op::Region(Arc::new(Region { widths, edges })),
                    vec![ids[&root]],
                )?;
            }
        }
        Ok(())
    }
}

fn filtered(q: &LogicalPlan, ps: Vec<Test>) -> LogicalPlan {
    if ps.is_empty() {
        return q.clone();
    }
    LogicalPlan {
        width: q.width,
        node: Node::Restrict(Box::new(q.clone()), ps),
    }
}
// Keep a contiguous join region available for every rotation after pushing.
fn join_side(q: &LogicalPlan, ps: Vec<Test>) -> LogicalPlan {
    if !ps.is_empty() && matches!(q.node, Node::Join(..)) {
        return push_layer(q, &ps).expect("join");
    }
    filtered(q, ps)
}
fn push_layer(q: &LogicalPlan, ps: &[Test]) -> Option<LogicalPlan> {
    let node = match &q.node {
        Node::Map(c, cols) => {
            let inner = ps
                .iter()
                .map(|&Test(col, op, v)| Test(col.through(cols), op, v))
                .collect();
            Node::Map(Box::new(filtered(c, inner)), cols.clone())
        }
        Node::Join(l, r, a, b) => {
            let (left, mut right): (Vec<_>, Vec<_>) =
                ps.iter().copied().partition(|p| p.0.index < l.width);
            for p in &mut right {
                p.0.index -= l.width;
            }
            Node::Join(
                Box::new(join_side(l, left)),
                Box::new(join_side(r, right)),
                *a,
                *b,
            )
        }
        Node::Fold(c, Some(k), agg) => {
            let (mut keys, rest): (Vec<_>, Vec<_>) =
                ps.iter().copied().partition(|p| p.0.index == 0);
            if keys.is_empty() {
                return None;
            }
            for p in &mut keys {
                p.0.index = *k;
            }
            let grouped = LogicalPlan {
                width: q.width,
                node: Node::Fold(Box::new(filtered(c, keys)), Some(*k), *agg),
            };
            return Some(filtered(&grouped, rest));
        }
        _ => return None,
    };
    Some(LogicalPlan {
        width: q.width,
        node,
    })
}

#[derive(Default)]
struct Splits(BTreeMap<usize, Vec<(usize, usize)>>);
impl Splits {
    fn seed(&mut self, q: &LogicalPlan, i: &mut usize) -> usize {
        if let Node::Join(l, r, ..) = &q.node {
            let a = self.seed(l, i);
            let b = self.seed(r, i);
            self.0.entry(a | b).or_default().push((a, b));
            a | b
        } else {
            let slot = 1 << *i;
            *i += 1;
            slot
        }
    }
    fn close(&mut self, rules: &RuleSet, limits: Limits, used: usize) -> Result<(), Error> {
        let mut count = used + self.0.len();
        for _ in 0..limits.rounds {
            let old = self.0.clone();
            let before = count;
            let mut add = |a, b| -> Result<(), Error> {
                let class = self.0.entry(a | b).or_default();
                if !class.contains(&(a, b)) {
                    if count >= limits.nodes {
                        return Err(Error::NodeLimit);
                    }
                    count += 1;
                    class.push((a, b));
                }
                Ok(())
            };
            for &(l, r) in old.values().flatten() {
                if rules.contains(&Rule::JoinCommute) {
                    add(r, l)?;
                }
                if rules.contains(&Rule::JoinAssociate) {
                    for &(a, b) in old.get(&l).into_iter().flatten() {
                        add(b, r)?;
                        add(a, b | r)?;
                    }
                    for &(b, c) in old.get(&r).into_iter().flatten() {
                        add(l, b)?;
                        add(l | b, c)?;
                    }
                }
            }
            if count == before {
                return Ok(());
            }
        }
        Err(Error::RoundLimit)
    }
}

#[derive(Clone, Debug)]
pub struct Expression {
    op: Op,
    children: Vec<Self>,
}
impl crate::egraph::Candidates<Expression> for RelationalGraph {
    fn enumerate(&self, emit: impl FnMut(&Expression)) -> Result<usize, Error> {
        self.visit(emit)
    }
}
pub type Plan = crate::egraph::Plan<Expression>;

impl RelationalGraph {
    fn count(&self, id: Id, memo: &mut [usize]) -> Result<usize, Error> {
        if memo[id] != 0 {
            return Ok(memo[id]);
        }
        let mut n = 0usize;
        for alt in &self.classes[id] {
            let mut size = 1usize;
            for &child in &alt.children {
                size = size
                    .checked_mul(self.count(child, memo)?)
                    .ok_or(Error::ExpressionLimit)?;
            }
            n = n.checked_add(size).ok_or(Error::ExpressionLimit)?;
            if n > self.limits.expressions {
                return Err(Error::ExpressionLimit);
            }
        }
        memo[id] = n;
        Ok(n)
    }
    fn decode(&self, id: Id, mut index: usize, memo: &[usize]) -> Expression {
        for alt in &self.classes[id] {
            let size = alt.children.iter().map(|&c| memo[c]).product::<usize>();
            if index < size {
                let children = alt
                    .children
                    .iter()
                    .map(|&c| {
                        let slot = index % memo[c];
                        index /= memo[c];
                        self.decode(c, slot, memo)
                    })
                    .collect();
                return Expression {
                    op: alt.op.clone(),
                    children,
                };
            }
            index -= size;
        }
        unreachable!("index checked against expression count")
    }
    /// Check the expression bound before decoding any complete plan.
    pub fn visit(&self, mut emit: impl FnMut(&Expression)) -> Result<usize, Error> {
        let mut memo = vec![0; self.classes.len()];
        let n = self.count(self.root, &mut memo)?;
        for i in 0..n {
            emit(&self.decode(self.root, i, &memo));
        }
        Ok(n)
    }
    pub fn extract(&self, objective: Objective, limits: Constraints) -> Result<Plan, Error> {
        self.extract_with(objective, limits, Expression::estimate)
    }
    pub fn extract_with(
        &self,
        objective: Objective,
        limits: Constraints,
        estimate: impl Fn(&Expression) -> CostEstimate,
    ) -> Result<Plan, Error> {
        crate::egraph::extract_plans(objective, limits, estimate, self)
    }
}

impl Expression {
    /// Inspect operators in postorder without exposing editable expressions.
    pub fn operators(&self) -> Vec<&'static str> {
        let mut names: Vec<_> = self.children.iter().flat_map(Self::operators).collect();
        names.push(match self.op {
            Op::Source(_) => "source",
            Op::Filter(_) => "restrict",
            Op::Project(_) => "map",
            Op::Reduce(Some(_), _) => "group_by.fold",
            Op::Reduce(None, _) => "fold",
            Op::Accumulate(_, _, Some(_)) => "map_accumulate",
            Op::Accumulate(_, _, None) => "accumulate",
            Op::Region(_) => "restore_order",
            Op::Slot(_) => "slot",
            Op::Pair => "join",
        });
        names
    }
    /// Join trees in outermost-first order, with local occurrence slots.
    pub fn joins(&self) -> Vec<JoinTree> {
        let mut out = vec![];
        if matches!(self.op, Op::Region(_)) {
            out.push(self.children[0].tree());
        }
        for child in &self.children {
            out.extend(child.joins());
        }
        out
    }
    fn tree(&self) -> JoinTree {
        match self.op {
            Op::Slot(i) => JoinTree::Leaf(i),
            Op::Pair => self.children[0].tree().join(self.children[1].tree()),
            _ => unreachable!(),
        }
    }
    fn fill(&self, data: &mut [Vec<Row>]) {
        match self.op {
            Op::Slot(i) => data[i] = self.children[0].execute(),
            Op::Pair => {
                for child in &self.children {
                    child.fill(data)
                }
            }
            _ => unreachable!(),
        }
    }
    pub fn execute(&self) -> Vec<Row> {
        let input = || self.children[0].execute();
        match &self.op {
            Op::Source(rows) => rows.to_vec(),
            Op::Filter(ps) => input()
                .into_iter()
                .filter(|x| ps.iter().all(|p| p.matches(x)))
                .collect(),
            Op::Project(cols) => input()
                .iter()
                .map(|x| cols.iter().map(|c| c.get(x)).collect())
                .collect(),
            Op::Reduce(Some(k), agg) => group_by(input(), |r| r[*k])
                .fold_groups(|_| 0, |a, r| agg.step(a, r))
                .map(|(&k, v)| vec![k, v])
                .collect(),
            Op::Reduce(None, agg) => vec![vec![input().iter().fold(0, |a, r| agg.step(a, r))]],
            Op::Accumulate(key, agg, projection) => {
                let mut groups = BTreeMap::new();
                let mut total = 0i64;
                for row in input() {
                    let value = |i: usize| {
                        projection
                            .as_ref()
                            .map_or_else(|| row[i], |cols| cols[i].get(&row))
                    };
                    let acc = match key {
                        Some(k) => groups.entry(value(*k)).or_insert(0i64),
                        None => &mut total,
                    };
                    *acc = acc.wrapping_add(match agg {
                        Aggregate::Count => 1,
                        Aggregate::Sum(i) => value(*i),
                    });
                }
                if key.is_some() {
                    groups.into_iter().map(|(k, v)| vec![k, v]).collect()
                } else {
                    vec![vec![total]]
                }
            }
            Op::Region(layout) => {
                let mut data = vec![vec![]; layout.widths.len()];
                self.children[0].fill(&mut data);
                let mut g = JoinGraph::new(data.iter().map(Vec::len).collect::<Vec<_>>()).unwrap();
                for &(a, b) in &layout.edges {
                    let (i, x) = layout.locate(a);
                    let (j, y) = layout.locate(b);
                    g.connect(
                        i,
                        data[i].iter().map(|r| r[x]),
                        j,
                        data[j].iter().map(|r| r[y]),
                    )
                    .unwrap();
                }
                Auto.graph_with_tree(&g, self.children[0].tree())
                    .unwrap()
                    .positions()
                    .into_iter()
                    .map(|ids| {
                        ids.into_iter()
                            .enumerate()
                            .flat_map(|(i, j)| data[i][j].iter().copied())
                            .collect()
                    })
                    .collect()
            }
            Op::Slot(_) | Op::Pair => unreachable!("private join fragment"),
        }
    }
    /// Heuristic unit costs, not measured bytes or elapsed time.
    pub fn estimate(&self) -> CostEstimate {
        let s = self.stats(None);
        CostEstimate::memory(s.work, s.peak, s.work)
    }
    fn stats(&self, layout: Option<&Region>) -> Stats {
        if let Op::Source(rows) = &self.op {
            let n = rows.len() as u64;
            return Stats {
                n,
                work: n,
                peak: n,
                mask: 0,
            };
        }
        if let Op::Region(r) = &self.op {
            let mut s = self.children[0].stats(Some(r));
            s.work = s.work.saturating_add(
                s.n.saturating_mul(1 + u64::from(s.n.checked_ilog2().unwrap_or(0))),
            );
            s.mask = 0;
            return s;
        }
        let mut s = self.children[0].stats(layout);
        let n = s.n;
        let (out, extra, temp) = match &self.op {
            Op::Slot(i) => {
                s.mask = 1 << i;
                return s;
            }
            Op::Pair => {
                let r = self.children[1].stats(layout);
                let region = layout.unwrap();
                let keyed = region.edges.iter().any(|&(a, b)| {
                    let x = 1 << region.locate(a).0;
                    let y = 1 << region.locate(b).0;
                    (x & s.mask != 0 && y & r.mask != 0) || (y & s.mask != 0 && x & r.mask != 0)
                });
                s.mask |= r.mask;
                let product = n.saturating_mul(r.n);
                let out = if keyed && product > 0 {
                    n.max(r.n)
                } else {
                    product
                };
                let costs = Auto.explain_join(
                    crate::JoinProperties {
                        equality: keyed,
                        hashable: keyed,
                        ordered: false,
                        indexed: false,
                    },
                    n,
                    r.n,
                    out,
                );
                s.work = s.work.saturating_add(r.work);
                s.peak = s.peak.max(n.saturating_add(r.peak));
                (
                    out,
                    costs.minimum_work(),
                    n.saturating_add(r.n)
                        .saturating_add(out)
                        .saturating_mul(region.widths.len() as u64),
                )
            }
            Op::Filter(ps) => (n.div_ceil(2), n.saturating_mul(ps.len() as u64), n),
            Op::Project(cols) => {
                let work = n.saturating_mul(cols.len() as u64);
                (n, work, work)
            }
            Op::Reduce(Some(_), _) => (
                n,
                n.saturating_mul(2 + u64::from(n.checked_ilog2().unwrap_or(0))),
                n.saturating_mul(4),
            ),
            Op::Accumulate(Some(_), _, _) => (
                n,
                n.saturating_mul(1 + u64::from(n.checked_ilog2().unwrap_or(0))),
                n.saturating_mul(3),
            ),
            Op::Accumulate(None, _, _) | Op::Reduce(None, _) => (1, n, 1),
            _ => unreachable!(),
        };
        s.work = s.work.saturating_add(extra);
        s.peak = s.peak.max(temp);
        s.n = out;
        s
    }
}
struct Stats {
    n: u64,
    work: u64,
    peak: u64,
    mask: usize,
}
impl Region {
    fn locate(&self, mut col: usize) -> (usize, usize) {
        for (i, &w) in self.widths.iter().enumerate() {
            if col < w {
                return (i, col);
            }
            col -= w;
        }
        unreachable!("validated column")
    }
}
