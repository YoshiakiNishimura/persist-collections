//! Equality joins over a graph of frozen occurrence columns.
use super::{JoinProperties, JoinTable};
use crate::{Auto, JoinCosts};
use std::collections::BTreeMap;

const LIMIT: usize = 10;
#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub enum GraphError {
    InputCount,
    Endpoint,
    ColumnLength,
    InvalidTree,
}
impl std::fmt::Display for GraphError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::InputCount => "expected 2 to 10 graph inputs",
            Self::Endpoint => "expected distinct valid input indices",
            Self::ColumnLength => "key column does not match input length",
            Self::InvalidTree => "each input must occur exactly once",
        })
    }
}
impl std::error::Error for GraphError {}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum JoinTree {
    Leaf(usize),
    Branch(Box<Self>, Box<Self>),
}
impl JoinTree {
    pub fn join(self, other: Self) -> Self {
        Self::Branch(Box::new(self), Box::new(other))
    }
}

struct Edge {
    a: usize,
    b: usize,
    x: Vec<usize>,
    y: Vec<usize>,
    selectivity: f64,
}
impl Edge {
    fn mask(&self) -> usize {
        (1 << self.a) | (1 << self.b)
    }
    fn crosses(&self, l: usize, r: usize) -> bool {
        let m = self.mask();
        m & l != 0 && m & r != 0
    }
    fn key(&self, side: usize, row: &[usize]) -> usize {
        if side & (1 << self.a) != 0 {
            self.x[row[self.a]]
        } else {
            self.y[row[self.b]]
        }
    }
}

/// Inputs are identified by declaration position. Each edge freezes two
/// equally typed key columns in original occurrence order.
pub struct JoinGraph {
    lengths: Vec<usize>,
    edges: Vec<Edge>,
}
impl JoinGraph {
    pub fn new(lengths: impl Into<Vec<usize>>) -> Result<Self, GraphError> {
        let lengths = lengths.into();
        if !(2..=LIMIT).contains(&lengths.len()) {
            return Err(GraphError::InputCount);
        }
        Ok(Self {
            lengths,
            edges: Vec::new(),
        })
    }

    /// An independent dictionary per edge permits heterogeneous key domains.
    pub fn connect<K: Ord>(
        &mut self,
        a: usize,
        x: impl IntoIterator<Item = K>,
        b: usize,
        y: impl IntoIterator<Item = K>,
    ) -> Result<(), GraphError> {
        if a == b || a >= self.lengths.len() || b >= self.lengths.len() {
            return Err(GraphError::Endpoint);
        }
        let mut dictionary = BTreeMap::new();
        let mut encode = |key: K| {
            let id = dictionary.len();
            *dictionary.entry(key).or_insert(id)
        };
        let x: Vec<_> = x.into_iter().map(&mut encode).collect();
        let y: Vec<_> = y.into_iter().map(encode).collect();
        if x.len() != self.lengths[a] || y.len() != self.lengths[b] {
            return Err(GraphError::ColumnLength);
        }
        let mut counts = vec![0usize; dictionary.len()];
        for &k in &x {
            counts[k] += 1;
        }
        let hits: u128 = y.iter().map(|&k| counts[k] as u128).sum();
        let pairs = (x.len() as u128) * (y.len() as u128);
        self.edges.push(Edge {
            a,
            b,
            x,
            y,
            selectivity: hits as f64 / pairs.max(1) as f64,
        });
        Ok(())
    }

    fn full(&self) -> usize {
        (1 << self.lengths.len()) - 1
    }

    // Exact marginal selectivities, independence approximation for conjunctions.
    // A subset must have the same estimate regardless of its chosen split.
    fn estimate(&self, mask: usize) -> u64 {
        let mut n = 1.0;
        for (i, &len) in self.lengths.iter().enumerate() {
            if mask & (1 << i) != 0 {
                n *= len as f64;
            }
        }
        for e in &self.edges {
            if e.mask() & mask == e.mask() {
                n *= e.selectivity;
            }
        }
        n.ceil() as u64
    }

    fn costs(&self, l: usize, r: usize, counts: &[u64]) -> JoinCosts {
        let keyed = self.edges.iter().any(|e| e.crosses(l, r));
        Auto.explain_join(
            JoinProperties {
                equality: keyed,
                hashable: keyed,
                ordered: false,
                indexed: false,
            },
            counts[l],
            counts[r],
            counts[l | r],
        )
    }
}

pub struct GraphPlan<'a> {
    graph: &'a JoinGraph,
    tree: JoinTree,
    costs: Vec<JoinCosts>,
    work: u64,
}

impl Auto {
    /// Enumerate all bipartitions. Both inputs are unordered and unindexed,
    /// so exchanging children has identical estimated cost.
    pub fn plan_graph(self, g: &JoinGraph) -> GraphPlan<'_> {
        let full = g.full();
        let counts: Vec<_> = (0..=full).map(|s| g.estimate(s)).collect();
        let mut dp = vec![(0u64, 0usize); full + 1];
        for s in 1..=full {
            let mut l = (s - 1) & s;
            while l != 0 {
                let r = s ^ l;
                if l < r {
                    let cost = dp[l]
                        .0
                        .saturating_add(dp[r].0)
                        .saturating_add(g.costs(l, r, &counts).minimum_work());
                    if dp[s].1 == 0 || cost < dp[s].0 {
                        dp[s] = (cost, l);
                    }
                }
                l = (l - 1) & s;
            }
        }
        fn build(dp: &[(u64, usize)], s: usize) -> JoinTree {
            let l = dp[s].1;
            if l == 0 {
                JoinTree::Leaf(s.trailing_zeros() as usize)
            } else {
                build(dp, l).join(build(dp, s ^ l))
            }
        }
        self.graph_with_tree(g, build(&dp, full))
            .expect("disjoint subset partition")
    }

    pub fn graph_with_tree(
        self,
        g: &JoinGraph,
        tree: JoinTree,
    ) -> Result<GraphPlan<'_>, GraphError> {
        fn visit(
            g: &JoinGraph,
            t: &JoinTree,
            counts: &mut [u64],
            costs: &mut Vec<JoinCosts>,
        ) -> Result<usize, GraphError> {
            let mask = match t {
                JoinTree::Leaf(i) if *i < g.lengths.len() => 1 << i,
                JoinTree::Leaf(_) => return Err(GraphError::InvalidTree),
                JoinTree::Branch(a, b) => {
                    let l = visit(g, a, counts, costs)?;
                    let r = visit(g, b, counts, costs)?;
                    if l & r != 0 {
                        return Err(GraphError::InvalidTree);
                    }
                    counts[l | r] = g.estimate(l | r);
                    costs.push(g.costs(l, r, counts));
                    return Ok(l | r);
                }
            };
            counts[mask] = g.estimate(mask);
            Ok(mask)
        }
        let mut costs = Vec::new();
        if visit(g, &tree, &mut vec![0; g.full() + 1], &mut costs)? != g.full() {
            return Err(GraphError::InvalidTree);
        }
        let work = costs
            .iter()
            .copied()
            .map(JoinCosts::minimum_work)
            .fold(0u64, u64::saturating_add);
        Ok(GraphPlan {
            graph: g,
            tree,
            costs,
            work,
        })
    }
}

impl GraphPlan<'_> {
    pub fn tree(&self) -> &JoinTree {
        &self.tree
    }
    /// Binary estimates in postorder, ending with the root.
    pub fn steps(&self) -> &[JoinCosts] {
        &self.costs
    }
    pub fn estimated_work(&self) -> u64 {
        self.work
    }

    /// Materialize original row positions, sorted in declaration order.
    pub fn positions(&self) -> Vec<Vec<usize>> {
        let mut steps = self.costs.iter();
        let (_, mut out) = self.run(&self.tree, &mut steps);
        out.sort_unstable();
        out
    }
    fn run(
        &self,
        t: &JoinTree,
        steps: &mut std::slice::Iter<'_, JoinCosts>,
    ) -> (usize, Vec<Vec<usize>>) {
        let g = self.graph;
        match t {
            JoinTree::Leaf(i) => (
                1 << i,
                (0..g.lengths[*i])
                    .map(|j| {
                        let mut row = vec![0; g.lengths.len()];
                        row[*i] = j;
                        row
                    })
                    .collect(),
            ),
            JoinTree::Branch(a, b) => {
                let (l, x) = self.run(a, steps);
                let (r, y) = self.run(b, steps);
                let strategy = steps.next().unwrap().cheapest();
                let edges: Vec<_> = g.edges.iter().filter(|e| e.crosses(l, r)).collect();
                // Empty vectors compare equal, implementing a Cartesian product.
                let key = |mask, row: &Vec<usize>| {
                    edges.iter().map(|e| e.key(mask, row)).collect::<Vec<_>>()
                };
                let right = JoinTable::new(y, |row| key(r, row));
                let plan = right
                    .plan(x, |row| key(l, row), strategy)
                    .expect("unordered graph strategy");
                let out = plan
                    .iter()
                    .map(|(a, b)| {
                        let mut row = a.clone();
                        for (i, pos) in row.iter_mut().enumerate() {
                            if r & (1 << i) != 0 {
                                *pos = b[i];
                            }
                        }
                        row
                    })
                    .collect();
                (l | r, out)
            }
        }
    }
}
