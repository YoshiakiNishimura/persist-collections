//! A relation on two occurrence streams, evaluated in left-major order.
mod graph;
pub use graph::{GraphError, GraphPlan, JoinGraph, JoinTree};
mod order;
use crate::{folding::Input, mapping::Test};
pub use order::{JoinOrder, JoinOrderError, JoinStep};
use persist_collections_proof_kernel::{
    folding::Source,
    joining::{Product, Replay},
    mapping::Restricted,
};

struct Buffer<I: IntoIterator> {
    pending: Option<I>,
    rows: Vec<I::Item>,
    position: usize,
}

impl<T: Clone, I: IntoIterator<Item: Clone>> Replay<T> for Buffer<I> {
    type Right = I::Item;

    fn restart(&mut self) {
        if let Some(input) = self.pending.take() {
            self.rows = input.into_iter().collect();
        }
        self.position = 0;
    }

    fn pull(&mut self) -> Option<Self::Right> {
        let item = self.rows.get(self.position)?.clone();
        self.position += 1;
        Some(item)
    }

    fn duplicate(&self, item: &T) -> T {
        item.clone()
    }
}

/// Inner join of two finite inputs. Each pair satisfying the relation is
/// emitted once per pair of occurrences, in left then right iteration order.
///
/// The first left item triggers buffering the right input once. The product
/// is streamed. Pass borrowed rows to avoid cloning owned data per candidate.
/// Takes O(m*n) comparisons and O(n) additional storage for n right items.
pub fn join<L: Clone, R: Clone>(
    left: impl IntoIterator<Item = L>,
    right: impl IntoIterator<Item = R>,
    relation: impl Fn(&L, &R) -> bool,
) -> impl Iterator<Item = (L, R)> {
    let mut stream = Restricted {
        input: Product {
            left: Input(left.into_iter()),
            right: Buffer {
                pending: Some(right),
                rows: Vec::new(),
                position: 0,
            },
            current: None,
        },
        predicate: Test(move |pair: &(L, R)| relation(&pair.0, &pair.1)),
    };
    std::iter::from_fn(move || stream.next_item()).fuse()
}

pub use persist_collections_proof_kernel::joining::JoinStrategy;
/// Ordered and indexed refer to the actual projected keys of this join.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct JoinProperties {
    pub equality: bool,
    pub hashable: bool,
    pub ordered: bool,
    pub indexed: bool,
}

/// Resolve a request using verified properties. None rejects an incompatible request.
pub fn choose_join(request: JoinStrategy, p: JoinProperties) -> Option<JoinStrategy> {
    persist_collections_proof_kernel::joining::choose(
        request, p.equality, p.hashable, p.ordered, p.indexed,
    )
}
use std::{
    collections::{BTreeMap, HashMap},
    hash::Hash,
    ops::Range,
};

/// An explicit strategy lacks one or more required properties.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UnsupportedJoin {
    pub requested: JoinStrategy,
    pub properties: JoinProperties,
}

impl std::fmt::Display for UnsupportedJoin {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{:?} join is unavailable for {:?}",
            self.requested, self.properties
        )
    }
}
impl std::error::Error for UnsupportedJoin {}

/// A general predicate supplies no equality guarantee. Auto uses nested loops.
pub fn join_with<L: Clone, R: Clone>(
    left: impl IntoIterator<Item = L>,
    right: impl IntoIterator<Item = R>,
    relation: impl Fn(&L, &R) -> bool,
    requested: JoinStrategy,
) -> Result<impl Iterator<Item = (L, R)>, UnsupportedJoin> {
    let properties = JoinProperties {
        equality: false,
        hashable: false,
        ordered: false,
        indexed: false,
    };
    choose_join(requested, properties).ok_or(UnsupportedJoin {
        requested,
        properties,
    })?;
    Ok(join(left, right, relation))
}

/// A right-hand snapshot with projected keys. Rows and their optional
/// index are inseparable. Keep comparison and key semantics stable.
pub struct JoinTable<K, R> {
    rows: Vec<(K, R)>,
    ordered: bool,
    index: Option<BTreeMap<K, Vec<usize>>>,
}

fn ordered<K: Ord, T>(rows: &[(K, T)]) -> bool {
    rows.windows(2).all(|w| w[0].0 <= w[1].0)
}

enum Access<'a> {
    Nested,
    Hash {
        buckets: Vec<Vec<usize>>,
        slots: Vec<Option<usize>>,
    },
    Merge(Vec<Range<usize>>),
    Index(Vec<&'a [usize]>),
}

/// Prepared equijoin. Input rows are retained, output pairs are streamed.
pub struct JoinPlan<'a, K, L, R> {
    left: Vec<(K, L)>,
    right: &'a [(K, R)],
    properties: JoinProperties,
    costs: Option<crate::JoinCosts>,
    access: Access<'a>,
}

impl<K: Ord, R> JoinTable<K, R> {
    pub fn new(right: impl IntoIterator<Item = R>, key: impl Fn(&R) -> K) -> Self {
        let rows: Vec<_> = right.into_iter().map(|r| (key(&r), r)).collect();
        Self {
            ordered: ordered(&rows),
            rows,
            index: None,
        }
    }

    /// Build a reusable ordered index once. Posting positions follow input order.
    pub fn with_index(mut self) -> Self
    where
        K: Clone,
    {
        let mut index = BTreeMap::<K, Vec<usize>>::new();
        for (i, (key, _)) in self.rows.iter().enumerate() {
            index.entry(key.clone()).or_default().push(i);
        }
        self.index = Some(index);
        self
    }

    /// Plan an equality join using the right projection chosen at construction.
    pub fn plan<L>(
        &self,
        left: impl IntoIterator<Item = L>,
        key: impl Fn(&L) -> K,
        requested: JoinStrategy,
    ) -> Result<JoinPlan<'_, K, L, R>, UnsupportedJoin>
    where
        K: Hash,
    {
        self.prepare(left, key, requested, Some(hash_access), |_, _| None, None)
    }

    /// Also works for ordered keys without Hash. Excludes temporary hash lookup.
    pub fn plan_ordered<L>(
        &self,
        left: impl IntoIterator<Item = L>,
        key: impl Fn(&L) -> K,
        requested: JoinStrategy,
    ) -> Result<JoinPlan<'_, K, L, R>, UnsupportedJoin> {
        self.prepare(left, key, requested, None, |_, _| None, None)
    }

    pub(crate) fn optimized<L>(
        &self,
        left: impl IntoIterator<Item = L>,
        key: impl Fn(&L) -> K,
        hint: impl Fn(&K, u64) -> Option<u64>,
    ) -> JoinPlan<'_, K, L, R>
    where
        K: Hash,
    {
        self.prepare(left, key, JoinStrategy::Auto, Some(hash_access), hint, None)
            .expect("nested loop is always available")
    }

    /// Check current projected key order and index availability on every call.
    pub fn plan_adaptive<L>(
        &self,
        left: impl IntoIterator<Item = L>,
        key: impl Fn(&L) -> K,
        stream: &mut crate::adaptive::AdaptiveJoin,
    ) -> JoinPlan<'_, K, L, R>
    where
        K: Hash,
    {
        self.prepare(
            left,
            key,
            JoinStrategy::Auto,
            Some(hash_access),
            |_, _| None,
            Some(stream),
        )
        .expect("nested loop is always available")
    }

    fn prepare<L>(
        &self,
        left: impl IntoIterator<Item = L>,
        key: impl Fn(&L) -> K,
        requested: JoinStrategy,
        hash: Option<HashBuilder<K, L, R>>,
        hint: impl Fn(&K, u64) -> Option<u64>,
        stream: Option<&mut crate::adaptive::AdaptiveJoin>,
    ) -> Result<JoinPlan<'_, K, L, R>, UnsupportedJoin> {
        let left: Vec<_> = left.into_iter().map(|l| (key(&l), l)).collect();
        let properties = JoinProperties {
            equality: true,
            hashable: hash.is_some(),
            ordered: self.ordered && ordered(&left),
            indexed: self.index.is_some(),
        };
        let costs = (requested == JoinStrategy::Auto).then(|| {
            let matches = crate::statistics::join_matches(&left, &self.rows, hint);
            crate::Auto.explain_join(
                properties,
                left.len() as u64,
                self.rows.len() as u64,
                matches,
            )
        });
        let path = match (stream, costs.as_ref()) {
            (Some(s), Some(q)) => s.decide(q),
            (_, Some(q)) => q.cheapest(),
            _ => requested,
        };
        let strategy = choose_join(path, properties).ok_or(UnsupportedJoin {
            requested,
            properties,
        })?;
        let access = match strategy {
            JoinStrategy::NestedLoop => Access::Nested,
            JoinStrategy::Hash => hash.expect("hash capability")(&left, &self.rows),
            JoinStrategy::Index => {
                let index = self.index.as_ref().expect("indexed snapshot");
                Access::Index(
                    left.iter()
                        .map(|(k, _)| index.get(k).map_or(&[][..], Vec::as_slice))
                        .collect(),
                )
            }
            JoinStrategy::Merge => {
                // Advance only past strictly smaller keys. Reuse the entire
                // equal run when the left key occurs more than once.
                let (mut start, mut end) = (0, 0);
                let ranges = left
                    .iter()
                    .map(|(k, _)| {
                        while start < self.rows.len() && self.rows[start].0 < *k {
                            start += 1;
                        }
                        end = end.max(start);
                        while end < self.rows.len() && self.rows[end].0 == *k {
                            end += 1;
                        }
                        start..end
                    })
                    .collect();
                Access::Merge(ranges)
            }
            JoinStrategy::Auto => unreachable!("resolved by choose_join"),
        };
        Ok(JoinPlan {
            left,
            costs,
            right: &self.rows,
            properties,
            access,
        })
    }
}

type HashBuilder<K, L, R> = fn(&[(K, L)], &[(K, R)]) -> Access<'static>;

fn hash_access<K: Eq + Hash, L, R>(left: &[(K, L)], right: &[(K, R)]) -> Access<'static> {
    let mut slots_by_key = HashMap::new();
    let mut buckets: Vec<Vec<usize>> = Vec::new();
    for (i, (k, _)) in right.iter().enumerate() {
        let slot = *slots_by_key.entry(k).or_insert_with(|| {
            buckets.push(Vec::new());
            buckets.len() - 1
        });
        buckets[slot].push(i);
    }
    let slots = left
        .iter()
        .map(|(k, _)| slots_by_key.get(k).copied())
        .collect();
    Access::Hash { buckets, slots }
}

impl<K: Eq, L, R> JoinPlan<'_, K, L, R> {
    /// Manual requests skip estimation.
    pub fn costs(&self) -> Option<&crate::JoinCosts> {
        self.costs.as_ref()
    }

    pub fn properties(&self) -> JoinProperties {
        self.properties
    }
    pub fn strategy(&self) -> JoinStrategy {
        match self.access {
            Access::Nested => JoinStrategy::NestedLoop,
            Access::Hash { .. } => JoinStrategy::Hash,
            Access::Index(_) => JoinStrategy::Index,
            Access::Merge(_) => JoinStrategy::Merge,
        }
    }

    /// Emit borrowed pairs in left-major order, retaining every occurrence.
    pub fn iter(&self) -> impl Iterator<Item = (&L, &R)> {
        self.iter_positions()
            .map(move |(l, j)| (l, &self.right[j].1))
    }

    fn iter_positions(&self) -> impl Iterator<Item = (&L, usize)> {
        self.left.iter().enumerate().flat_map(move |(i, (key, l))| {
            let positions = match &self.access {
                Access::Index(postings) => Some(postings[i]),
                Access::Hash { buckets, slots } => {
                    Some(slots[i].map_or(&[][..], |slot| buckets[slot].as_slice()))
                }
                _ => None,
            };
            let range = match &self.access {
                Access::Merge(ranges) => ranges[i].clone(),
                _ => 0..positions.map_or(self.right.len(), <[usize]>::len),
            };
            range.filter_map(move |j| {
                let pos = positions.map_or(j, |ids| ids[j]);
                let other = &self.right[pos].0;
                (key == other).then_some((l, pos))
            })
        })
    }
}
