//! Exact subset planning for left-deep inner joins on one shared key.
use super::{JoinProperties, JoinStrategy, JoinTable};
use crate::{
    Auto, JoinCosts, RecordPredicate, Statistics, WithStatistics, statistics::join_sample,
};
use std::{collections::BTreeMap, hash::Hash};

const LIMIT: usize = 12;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum JoinOrderError {
    InputCount,
    InvalidPermutation,
}

impl std::fmt::Display for JoinOrderError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::InputCount => "expected 2 to 12 join inputs",
            Self::InvalidPermutation => "expected each input position exactly once",
        })
    }
}
impl std::error::Error for JoinOrderError {}

#[derive(Clone, Copy, Debug)]
pub struct JoinStep {
    pub right: usize,
    pub costs: JoinCosts,
    pub strategy: JoinStrategy,
}

impl JoinStep {
    fn work(self) -> u64 {
        match self.strategy {
            JoinStrategy::NestedLoop => self.costs.nested,
            JoinStrategy::Merge => self.costs.merge.unwrap(),
            JoinStrategy::Index => self.costs.index.unwrap(),
            JoinStrategy::Hash => self.costs.hash.unwrap(),
            JoinStrategy::Auto => unreachable!(),
        }
        .work_units
    }
}

/// An immutable plan tied to the snapshots whose capabilities were checked.
pub struct JoinOrder<'a, K, R> {
    tables: &'a [JoinTable<K, R>],
    first: usize,
    steps: Vec<JoinStep>,
    work: u64,
}

impl<'a, K: Ord + Hash + Clone, R> JoinOrder<'a, K, R> {
    pub fn order(&self) -> impl Iterator<Item = usize> + '_ {
        std::iter::once(self.first).chain(self.steps.iter().map(|s| s.right))
    }
    pub fn steps(&self) -> &[JoinStep] {
        &self.steps
    }
    pub fn estimated_work(&self) -> u64 {
        self.work
    }

    /// Original occurrence positions, in declaration order. No estimated
    /// count is used to size, truncate or skip an intermediate.
    pub fn positions(&self) -> Vec<Vec<usize>> {
        let first = &self.tables[self.first];
        let mut rows: Vec<_> = (0..first.rows.len())
            .map(|i| {
                let mut ids = vec![0; self.tables.len()];
                ids[self.first] = i;
                ids
            })
            .collect();
        for step in &self.steps {
            if rows.is_empty() {
                break;
            }
            let right = &self.tables[step.right];
            let plan = right
                .plan(
                    rows,
                    |ids| first.rows[ids[self.first]].0.clone(),
                    step.strategy,
                )
                .expect("live capabilities are preserved by left-major enumeration");
            rows = plan
                .iter_positions()
                .map(|(ids, j)| {
                    let mut next = ids.clone();
                    next[step.right] = j;
                    next
                })
                .collect();
        }
        rows.sort_unstable();
        rows
    }

    pub fn execute(&self) -> Vec<Vec<&'a R>> {
        self.positions()
            .into_iter()
            .map(|ids| {
                ids.into_iter()
                    .enumerate()
                    .map(|(t, i)| &self.tables[t].rows[i].1)
                    .collect()
            })
            .collect()
    }
}

impl Auto {
    /// Minimize total estimated binary work across all left-deep permutations.
    pub fn plan_joins<'a, K: Ord + Hash + Clone, R>(
        self,
        tables: &'a [JoinTable<K, R>],
    ) -> Result<JoinOrder<'a, K, R>, JoinOrderError> {
        plan(tables, None, |_, _, _| None)
    }

    /// Compare a specified permutation using the same binary cost model.
    pub fn joins_in_order<'a, K: Ord + Hash + Clone, R>(
        self,
        tables: &'a [JoinTable<K, R>],
        order: &[usize],
    ) -> Result<JoinOrder<'a, K, R>, JoinOrderError> {
        plan(tables, Some(order), |_, _, _| None)
    }
}

impl<S, const N: usize> WithStatistics<'_, [S; N]> {
    /// One advisory text-key summary per input, in declaration order.
    pub fn plan_joins<'a, K: Ord + Hash + Clone, R>(
        &self,
        tables: &'a [JoinTable<K, R>; N],
    ) -> Result<JoinOrder<'a, K, R>, JoinOrderError>
    where
        S: for<'k> Statistics<&'k K>,
    {
        plan(tables, None, |t, k, n| {
            self.0[t]
                .estimate(&RecordPredicate::TextEq(k), n)
                .map(|e| e.matches)
        })
    }
}

fn plan<'a, K: Ord + Hash + Clone, R>(
    tables: &'a [JoinTable<K, R>],
    fixed: Option<&[usize]>,
    hint: impl Fn(usize, &K, u64) -> Option<u64>,
) -> Result<JoinOrder<'a, K, R>, JoinOrderError> {
    let n = tables.len();
    if !(2..=LIMIT).contains(&n) {
        return Err(JoinOrderError::InputCount);
    }
    if let Some(order) = fixed {
        let mut ids = order.to_vec();
        ids.sort_unstable();
        if ids.into_iter().ne(0..n) {
            return Err(JoinOrderError::InvalidPermutation);
        }
    }
    let size = 1usize << n;
    let freq: Vec<_> = tables
        .iter()
        .enumerate()
        .map(|(t, table)| {
            let mut f = join_sample(&table.rows);
            let len = table.rows.len() as u64;
            for (key, count) in &mut f {
                *count = hint(t, key, len).unwrap_or(*count).min(len);
            }
            // Inconsistent hints must not assign more than the live mass.
            let mass: u128 = f.values().map(|&x| x as u128).sum();
            if mass > len as u128 {
                for count in f.values_mut() {
                    *count = (*count as u128 * len as u128 / mass) as u64;
                }
            }
            f
        })
        .collect();
    // A subset's frequency product and guaranteed ordering do not depend on
    // its construction order. Thus one cheapest prefix per subset suffices.
    let mut dist = vec![BTreeMap::new(); size];
    let mut counts = vec![0u64; size];
    let mut sorted = vec![true; size];
    let mut best = vec![None::<(u64, JoinStep)>; size];
    for mask in 1..size {
        let t = mask.trailing_zeros() as usize;
        let prev = mask & (mask - 1);
        sorted[mask] = sorted[prev] && tables[t].ordered;
        if prev == 0 {
            dist[mask] = freq[t].clone();
            counts[mask] = tables[t].rows.len() as u64;
            continue;
        }
        dist[mask] = dist[prev]
            .iter()
            .filter_map(|(&k, &v)| Some((k, v.saturating_mul(*freq[t].get(k)?))))
            .collect();
        counts[mask] = dist[mask].values().copied().fold(0u64, u64::saturating_add);
        for (j, table) in tables.iter().enumerate() {
            if mask & (1 << j) == 0 || fixed.is_some_and(|p| p[mask.count_ones() as usize - 1] != j)
            {
                continue;
            }
            let left = mask ^ (1 << j);
            let before = if left.is_power_of_two() {
                if fixed.is_some_and(|p| left != 1 << p[0]) {
                    continue;
                }
                0
            } else if let Some((cost, _)) = best[left] {
                cost
            } else {
                continue;
            };
            let props = JoinProperties {
                equality: true,
                hashable: true,
                ordered: sorted[mask],
                indexed: table.index.is_some(),
            };
            let costs = Auto.explain_join(props, counts[left], counts[1 << j], counts[mask]);
            let step = JoinStep {
                right: j,
                strategy: costs.cheapest(),
                costs,
            };
            let work = before.saturating_add(step.work());
            if best[mask].is_none_or(|(old, _)| work < old) {
                best[mask] = Some((work, step));
            }
        }
    }
    let mut mask = size - 1;
    let work = best[mask].unwrap().0;
    let mut steps = Vec::new();
    while let Some((_, step)) = best[mask] {
        steps.push(step);
        mask ^= 1 << step.right;
    }
    steps.reverse();
    Ok(JoinOrder {
        tables,
        first: mask.trailing_zeros() as usize,
        steps,
        work,
    })
}
