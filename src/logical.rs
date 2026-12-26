//! Ordered relational expressions. See [typed] for generic rows and typed operators.
pub mod relational;
pub mod typed;
use crate::{Auto, JoinCosts, JoinGraph, JoinStrategy, JoinTable, JoinTree, fold, group_by, map};
use std::sync::Arc;

pub type Row = Vec<i64>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PlanError {
    Width { expected: usize, actual: usize },
    Column { index: usize, width: usize },
}
impl std::fmt::Display for PlanError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Width { expected, actual } => {
                write!(f, "expected {expected} columns, got {actual}")
            }
            Self::Column { index, width } => write!(f, "column {index} outside width {width}"),
        }
    }
}
impl std::error::Error for PlanError {}

/// One output column, evaluated with wrapping i64 arithmetic.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Column {
    index: usize,
    mul: i64,
    add: i64,
}
impl Column {
    pub fn new(index: usize) -> Self {
        Self {
            index,
            mul: 1,
            add: 0,
        }
    }
    pub fn affine(self, mul: i64, add: i64) -> Self {
        Self {
            index: self.index,
            mul: self.mul.wrapping_mul(mul),
            add: self.add.wrapping_mul(mul).wrapping_add(add),
        }
    }
    fn get(self, row: &Row) -> i64 {
        row[self.index]
            .wrapping_mul(self.mul)
            .wrapping_add(self.add)
    }
    fn through(self, projection: &[Self]) -> Self {
        projection[self.index].affine(self.mul, self.add)
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Compare {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Test(Column, Compare, i64);
impl Test {
    fn matches(self, row: &Row) -> bool {
        let x = self.0.get(row);
        match self.1 {
            Compare::Eq => x == self.2,
            Compare::Ne => x != self.2,
            Compare::Lt => x < self.2,
            Compare::Le => x <= self.2,
            Compare::Gt => x > self.2,
            Compare::Ge => x >= self.2,
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Aggregate {
    Count,
    Sum(usize),
}
impl Aggregate {
    fn step(self, a: i64, row: &Row) -> i64 {
        a.wrapping_add(match self {
            Self::Count => 1,
            Self::Sum(c) => row[c],
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LogicalPlan {
    width: usize,
    node: Node,
}
#[derive(Clone, Debug, PartialEq, Eq)]
enum Node {
    Source(Arc<[Row]>),
    Restrict(Box<LogicalPlan>, Vec<Test>),
    Map(Box<LogicalPlan>, Vec<Column>),
    Join(Box<LogicalPlan>, Box<LogicalPlan>, usize, usize),
    Fold(Box<LogicalPlan>, Option<usize>, Aggregate),
}

/// A partition can be inspected directly or reduced to a relation.
pub struct GroupedPlan {
    input: LogicalPlan,
    key: usize,
}
impl GroupedPlan {
    pub fn execute(&self) -> crate::Grouped<i64, Row> {
        group_by(self.input.execute(), |row| row[self.key])
    }
    pub fn fold(self, agg: Aggregate) -> Result<LogicalPlan, PlanError> {
        self.input.reduce(Some(self.key), agg)
    }
}
impl LogicalPlan {
    pub fn source(width: usize, rows: impl IntoIterator<Item = Row>) -> Result<Self, PlanError> {
        let rows: Arc<[Row]> = rows.into_iter().collect();
        if let Some(row) = rows.iter().find(|r| r.len() != width) {
            return Err(PlanError::Width {
                expected: width,
                actual: row.len(),
            });
        }
        Ok(Self {
            width,
            node: Node::Source(rows),
        })
    }
    fn check(&self, index: usize) -> Result<(), PlanError> {
        if index >= self.width {
            return Err(PlanError::Column {
                index,
                width: self.width,
            });
        }
        Ok(())
    }
    pub fn restrict(self, index: usize, cmp: Compare, value: i64) -> Result<Self, PlanError> {
        self.check(index)?;
        Ok(Self {
            width: self.width,
            node: Node::Restrict(Box::new(self), vec![Test(Column::new(index), cmp, value)]),
        })
    }
    pub fn map(self, columns: impl Into<Vec<Column>>) -> Result<Self, PlanError> {
        let cols = columns.into();
        for c in &cols {
            self.check(c.index)?;
        }
        Ok(Self {
            width: cols.len(),
            node: Node::Map(Box::new(self), cols),
        })
    }
    /// Equijoin. The output concatenates left then right columns.
    pub fn join(self, right: Self, l: usize, r: usize) -> Result<Self, PlanError> {
        self.check(l)?;
        right.check(r)?;
        Ok(Self {
            width: self.width + right.width,
            node: Node::Join(Box::new(self), Box::new(right), l, r),
        })
    }
    pub fn group_by(self, key: usize) -> Result<GroupedPlan, PlanError> {
        self.check(key)?;
        Ok(GroupedPlan { input: self, key })
    }
    pub fn fold(self, agg: Aggregate) -> Result<Self, PlanError> {
        self.reduce(None, agg)
    }
    fn reduce(self, key: Option<usize>, agg: Aggregate) -> Result<Self, PlanError> {
        if let Aggregate::Sum(i) = agg {
            self.check(i)?;
        }
        Ok(Self {
            width: if key.is_some() { 2 } else { 1 },
            node: Node::Fold(Box::new(self), key, agg),
        })
    }
    /// Reference interpretation, using the declared tree and nested loops.
    pub fn execute(&self) -> Vec<Row> {
        self.run(false, &mut Vec::new())
    }

    // A test references one column. Remap through projections and split
    // at concatenation boundaries. Aggregates define a new row domain.
    fn push(self, mut p: Test) -> Self {
        let width = self.width;
        let node = match self.node {
            Node::Map(q, cols) => {
                p.0 = p.0.through(&cols);
                Node::Map(Box::new(q.push(p)), cols)
            }
            Node::Join(l, r, a, b) => {
                if p.0.index < l.width {
                    Node::Join(Box::new(l.push(p)), r, a, b)
                } else {
                    p.0.index -= l.width;
                    Node::Join(l, Box::new(r.push(p)), a, b)
                }
            }
            Node::Restrict(q, mut tests) => {
                tests.push(p);
                Node::Restrict(q, tests)
            }
            other => Node::Restrict(Box::new(Self { width, node: other }), vec![p]),
        };
        Self { width, node }
    }
    fn rewrite(self) -> Self {
        let node = match self.node {
            Node::Source(_) => return self,
            Node::Restrict(input, tests) => {
                let mut q = input.rewrite();
                for test in tests {
                    q = q.push(test);
                }
                return q;
            }
            Node::Map(input, mut cols) => {
                let q = input.rewrite();
                if let Node::Map(base, prev) = q.node {
                    for c in &mut cols {
                        *c = c.through(&prev);
                    }
                    Node::Map(base, cols)
                } else {
                    Node::Map(Box::new(q), cols)
                }
            }
            Node::Join(l, r, a, b) => {
                Node::Join(Box::new(l.rewrite()), Box::new(r.rewrite()), a, b)
            }
            Node::Fold(q, k, f) => Node::Fold(Box::new(q.rewrite()), k, f),
        };
        Self {
            width: self.width,
            node,
        }
    }
    fn run(&self, auto: bool, trace: &mut Vec<JoinDecision>) -> Vec<Row> {
        match &self.node {
            Node::Source(rows) => rows.to_vec(),
            Node::Restrict(q, tests) => {
                let mut rows = q.run(auto, trace);
                rows.retain(|r| tests.iter().all(|p| p.matches(r)));
                rows
            }
            Node::Map(q, cols) => map(q.run(auto, trace), |r| {
                cols.iter().map(|c| c.get(&r)).collect()
            })
            .collect(),
            Node::Fold(q, key, agg) => {
                let rows = q.run(auto, trace);
                if let Some(k) = *key {
                    group_by(rows, |r| r[k])
                        .fold_groups(|_| 0, |a, r| agg.step(a, r))
                        .map(|(&k, v)| vec![k, v])
                        .collect()
                } else {
                    vec![vec![fold(&rows, 0, |a, r| agg.step(a, r))]]
                }
            }
            Node::Join(l, r, a, b) => {
                if auto && let Some(rows) = self.graph(trace) {
                    return rows;
                }
                let left = l.run(auto, trace);
                let right = JoinTable::new(r.run(auto, trace), |row| row[*b]);
                let path = if auto {
                    JoinStrategy::Auto
                } else {
                    JoinStrategy::NestedLoop
                };
                let plan = right
                    .plan(left, |row| row[*a], path)
                    .expect("nested loop available");
                if let Some(costs) = plan.costs() {
                    trace.push(JoinDecision::Binary(Box::new(*costs)));
                }
                plan.iter()
                    .map(|(x, y)| x.iter().chain(y).copied().collect())
                    .collect()
            }
        }
    }

    // Keep each maximal contiguous join region in declaration order.
    // Each subtree produces an interval of columns in that order.
    fn flatten<'a>(
        &'a self,
        offset: usize,
        inputs: &mut Vec<&'a Self>,
        edges: &mut Vec<(usize, usize)>,
    ) {
        if let Node::Join(l, r, a, b) = &self.node {
            l.flatten(offset, inputs, edges);
            r.flatten(offset + l.width, inputs, edges);
            edges.push((offset + a, offset + l.width + b));
        } else {
            inputs.push(self);
        }
    }
    fn graph(&self, trace: &mut Vec<JoinDecision>) -> Option<Vec<Row>> {
        let (mut inputs, mut edges) = (vec![], vec![]);
        self.flatten(0, &mut inputs, &mut edges);
        if !(3..=10).contains(&inputs.len()) {
            return None;
        }
        let data: Vec<_> = inputs.iter().map(|q| q.run(true, trace)).collect();
        let locate = |mut col: usize| {
            for (i, q) in inputs.iter().enumerate() {
                if col < q.width {
                    return (i, col);
                }
                col -= q.width;
            }
            unreachable!("validated column")
        };
        let mut g = JoinGraph::new(data.iter().map(Vec::len).collect::<Vec<_>>()).unwrap();
        for (a, b) in edges {
            let (i, x) = locate(a);
            let (j, y) = locate(b);
            g.connect(
                i,
                data[i].iter().map(|row| row[x]),
                j,
                data[j].iter().map(|row| row[y]),
            )
            .unwrap();
        }
        let plan = Auto.plan_graph(&g);
        trace.push(JoinDecision::Graph {
            tree: plan.tree().clone(),
            work: plan.estimated_work(),
        });
        Some(
            plan.positions()
                .into_iter()
                .map(|ids| {
                    ids.into_iter()
                        .enumerate()
                        .flat_map(|(i, j)| data[i][j].iter().copied())
                        .collect()
                })
                .collect(),
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JoinDecision {
    Binary(Box<JoinCosts>),
    Graph { tree: JoinTree, work: u64 },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OptimizedPlan(LogicalPlan);

/// Both the typed algebra and the checked integer-column frontend use Auto.
pub trait Optimizable {
    type Prepared<'a>
    where
        Self: 'a;
    fn prepare(&self) -> Self::Prepared<'_>;
}
impl Optimizable for LogicalPlan {
    type Prepared<'a> = OptimizedPlan;
    fn prepare(&self) -> OptimizedPlan {
        OptimizedPlan(self.clone().rewrite())
    }
}
impl Auto {
    pub fn optimize<'a, Q: Optimizable>(self, q: &'a Q) -> Q::Prepared<'a> {
        q.prepare()
    }
}
impl OptimizedPlan {
    pub fn logical(&self) -> &LogicalPlan {
        &self.0
    }
    pub fn execute(&self) -> Vec<Row> {
        self.0.run(true, &mut vec![])
    }
    pub fn execute_with_trace(&self) -> (Vec<Row>, Vec<JoinDecision>) {
        let mut trace = vec![];
        let rows = self.0.run(true, &mut trace);
        (rows, trace)
    }
}
