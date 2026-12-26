//! Inductive invariants over a fixed logical schema. Abstract iteration
//! limits never truncate concrete query results.
use super::*;
use domain::{Lattice, Reduced};

#[derive(Clone, Copy, Debug)]
pub struct Policy {
    /// Ordinary joins before dropping expanding ranges.
    pub delay: usize,
    /// Maximum ascending transfer evaluations, including the stability check.
    pub ascending: usize,
    /// Each proposal takes at most two additional transfer evaluations.
    pub narrowing: usize,
}
impl Default for Policy {
    fn default() -> Self {
        Self {
            delay: 2,
            ascending: 64,
            narrowing: 4,
        }
    }
}
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct Report {
    pub ascending: usize,
    pub widenings: usize,
    pub narrowings: usize,
    pub fallback: bool,
}
#[derive(Debug, Clone)]
pub struct Solution<T> {
    pub invariant: Reduced<T>,
    pub report: Report,
}
fn covers<T: Ord + Clone>(a: &Reduced<T>, x: &Reduced<T>) -> bool {
    // Use the raw component order. No equivalence test on arbitrary reductions.
    x.facts().refines(a.facts())
}
/// Analyze all finite unfoldings of a total, deterministic, sound transfer.
/// This computes an inductive overapproximation, not necessarily the least one.
/// Custom facts are never installed into an executable plan.
pub fn solve<T: Ord + Clone>(
    seed: Reduced<T>,
    step: impl Fn(&Reduced<T>) -> Reduced<T>,
    policy: Policy,
) -> Solution<T> {
    let mut report = Report::default();
    let mut a = seed.clone();
    for round in 0..policy.ascending {
        report.ascending += 1;
        let next = step(&a);
        if covers(&a, &seed) && covers(&a, &next) {
            for _ in 0..policy.narrowing {
                let candidate = a.narrow(&seed.join(&step(&a)));
                if candidate == a
                    || !covers(&a, &candidate)
                    || !covers(&candidate, &seed)
                    || !covers(&candidate, &step(&candidate))
                {
                    break;
                }
                report.narrowings += 1;
                a = candidate;
            }
            return Solution {
                invariant: a,
                report,
            };
        }
        let b = if round < policy.delay {
            a.join(&next)
        } else {
            report.widenings += 1;
            a.widen(&next)
        };
        if !covers(&b, &a) || !covers(&b, &next) {
            break;
        }
        a = b;
    }
    report.fallback = true;
    Solution {
        invariant: Product::top().reduce(),
        report,
    }
}

pub(super) struct Reach<'a, T> {
    edges: &'a [Vec<T>],
    from: usize,
    to: usize,
    seed: T,
}
impl<T: Ord + Clone> Reach<'_, T> {
    fn vertex(range: Interval<T>) -> Reduced<T> {
        let mut p = Product::top();
        p.card = Cardinality::ONE;
        p.fds.0.insert(FunctionalDependency {
            determinant: Support::new(),
            dependent: [0].into(),
        });
        p.ranges.constrain(0, range);
        p.reduce()
    }
    fn analyze(&self, policy: Policy) -> Solution<T> {
        // The abstract loop represents individual visited vertices. Cardinality
        // of the entire output is inferred separately after convergence.
        solve(
            Self::vertex(Interval::closed(self.seed.clone(), self.seed.clone())),
            |a| {
                let range = a.facts().ranges.get(0);
                let mut result = Interval::empty();
                for edge in self.edges {
                    let v = &edge[self.from];
                    if Interval::closed(v.clone(), v.clone()).refines(&range) {
                        let y = &edge[self.to];
                        result = result.join(&Interval::closed(y.clone(), y.clone()));
                    }
                }
                Self::vertex(result)
            },
            policy,
        )
    }
    pub(super) fn execute(&self) -> BTreeSet<T> {
        let mut outgoing = std::collections::BTreeMap::<&T, Vec<&T>>::new();
        for row in self.edges {
            outgoing
                .entry(&row[self.from])
                .or_default()
                .push(&row[self.to]);
        }
        let mut seen = BTreeSet::from([self.seed.clone()]);
        let mut pending = vec![&self.seed];
        while let Some(x) = pending.pop() {
            if let Some(ys) = outgoing.get(x) {
                for &y in ys {
                    if seen.insert(y.clone()) {
                        pending.push(y)
                    }
                }
            }
        }
        seen
    }
}
impl<'a, T: Ord + Clone> Catalog<'a, T> {
    /// Reflexive transitive closure from one seed. The result has one column,
    /// sorted and unique, even for cyclic graphs and repeated edges.
    pub fn reachable<'b>(
        &'b self,
        table: usize,
        from: usize,
        to: usize,
        seed: T,
        policy: Policy,
    ) -> Result<(Flow<'b, T>, Report), SchemaError> {
        let t = self.table(table)?;
        for i in [from, to] {
            if i >= t.width {
                return Err(SchemaError::Column(i));
            }
        }
        let q = Reach {
            edges: t.rows,
            from,
            to,
            seed,
        };
        let result = q.analyze(policy);
        let mut facts = Inferred::unknown(1);
        facts.add_key([0].into());
        facts.card = Cardinality::ONE.join(Cardinality::MANY);
        if let Some((l, h)) = result.invariant.facts().ranges.get(0).endpoints() {
            facts.tighten(0, l.clone(), h.clone());
        }
        Ok((
            Flow {
                catalog: self,
                facts: facts.normalize(),
                op: Op::Reach(q),
            },
            result.report,
        ))
    }
}
