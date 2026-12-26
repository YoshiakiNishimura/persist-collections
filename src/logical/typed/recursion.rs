//! Positive recursion over finite sets. Constructors preserve monotonicity;
//! only structurally additive bodies admit semi-naive evaluation.
//! As for other typed operators, callbacks must be total and pure.
use super::{Action, Builder, Execution, Expression, Kind, Plan, laws::Properties};
use std::{collections::BTreeSet, marker::PhantomData};

type Set<A> = BTreeSet<A>;
/// Private construction prevents arbitrary set functions and forged evidence.
pub struct Rule<A, B, F> {
    eval: F,
    additive: bool,
    types: PhantomData<fn(A) -> B>,
}
fn rule<A, B, F: Fn(&Set<A>) -> Set<B>>(eval: F, additive: bool) -> Rule<A, B, F> {
    Rule {
        eval,
        additive,
        types: PhantomData,
    }
}
pub fn variable<A: Ord + Clone>() -> Rule<A, A, impl Fn(&Set<A>) -> Set<A>> {
    rule(|s: &Set<A>| s.clone(), true)
}
impl<A: Ord, B: Ord, F: Fn(&Set<A>) -> Set<B>> Rule<A, B, F> {
    /// Evaluate a composed positive expression on a concrete input.
    pub fn apply(&self, input: &Set<A>) -> Set<B> {
        (self.eval)(input)
    }
    /// Conjunction is monotone but may mix witnesses from different inputs.
    pub fn intersection<G: Fn(&Set<A>) -> Set<B>>(
        self,
        other: Rule<A, B, G>,
    ) -> Rule<A, B, impl Fn(&Set<A>) -> Set<B>> {
        rule(
            move |x| {
                let y = (other.eval)(x);
                let mut out = (self.eval)(x);
                out.retain(|v| y.contains(v));
                out
            },
            false,
        )
    }
    pub fn then<C: Ord, G: Fn(&Set<B>) -> Set<C>>(
        self,
        g: Rule<B, C, G>,
    ) -> Rule<A, C, impl Fn(&Set<A>) -> Set<C>> {
        rule(
            move |s| (g.eval)(&(self.eval)(s)),
            self.additive && g.additive,
        )
    }
    pub fn restrict(self, p: impl Fn(&B) -> bool) -> Rule<A, B, impl Fn(&Set<A>) -> Set<B>> {
        rule(
            move |s| (self.eval)(s).into_iter().filter(&p).collect(),
            self.additive,
        )
    }
    pub fn map<C: Ord>(self, f: impl Fn(B) -> C) -> Rule<A, C, impl Fn(&Set<A>) -> Set<C>> {
        rule(
            move |s| (self.eval)(s).into_iter().map(&f).collect(),
            self.additive,
        )
    }
    /// Expand each row independently, e.g. probe a fixed lookup table.
    pub fn expand<C: Ord>(self, f: impl Fn(B) -> Vec<C>) -> Rule<A, C, impl Fn(&Set<A>) -> Set<C>> {
        rule(
            move |s| (self.eval)(s).into_iter().flat_map(&f).collect(),
            self.additive,
        )
    }
    pub fn union<G: Fn(&Set<A>) -> Set<B>>(
        self,
        g: Rule<A, B, G>,
    ) -> Rule<A, B, impl Fn(&Set<A>) -> Set<B>> {
        rule(
            move |s| {
                let mut out = (self.eval)(s);
                out.extend((g.eval)(s));
                out
            },
            self.additive && g.additive,
        )
    }
    /// A positive but potentially nonlinear join. Mixed old/new pairs
    /// require full evaluation even when each child is itself additive.
    pub fn join<C: Ord, D: Ord, G: Fn(&Set<A>) -> Set<C>>(
        self,
        g: Rule<A, C, G>,
        combine: impl Fn(&B, &C) -> Option<D>,
    ) -> Rule<A, D, impl Fn(&Set<A>) -> Set<D>> {
        rule(
            move |s| {
                let right = (g.eval)(s);
                let mut out = Set::new();
                for b in (self.eval)(s) {
                    for c in &right {
                        if let Some(d) = combine(&b, c) {
                            out.insert(d);
                        }
                    }
                }
                out
            },
            false,
        )
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct SeedOutsideDomain;
impl std::fmt::Display for SeedOutsideDomain {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("the seed must be a subset of the finite domain")
    }
}
impl std::error::Error for SeedOutsideDomain {}

struct Mu<A, F> {
    domain: Set<A>,
    seed: Set<A>,
    body: Rule<A, A, F>,
}
/// Least X = seed ∪ (domain ∩ body(X)). Only the feedback boundary
/// clips values. Intermediate results can have different types.
pub fn mu<A: Ord + Clone, F: Fn(&Set<A>) -> Set<A>>(
    domain: Set<A>,
    seed: Set<A>,
    body: Rule<A, A, F>,
) -> Result<Plan<impl Expression<Item = A>>, SeedOutsideDomain> {
    if !seed.is_subset(&domain) {
        return Err(SeedOutsideDomain);
    }
    Ok(Plan(Mu { domain, seed, body }))
}
impl<A: Ord + Clone, F: Fn(&Set<A>) -> Set<A>> Mu<A, F> {
    fn evaluate(&self, delta: bool) -> Set<A> {
        least(&self.domain, &self.seed, &self.body.eval, delta)
    }
}

fn least<A: Ord + Clone>(
    domain: &Set<A>,
    seed: &Set<A>,
    eval: &impl Fn(&Set<A>) -> Set<A>,
    delta: bool,
) -> Set<A> {
    let mut seen = seed.clone();
    let mut frontier = seed.clone();
    while seen.len() < domain.len() {
        let mut fresh = eval(if delta { &frontier } else { &seen });
        fresh.retain(|v| domain.contains(v) && !seen.contains(v));
        if fresh.is_empty() {
            break;
        }
        seen.extend(fresh.iter().cloned());
        frontier = fresh;
    }
    seen
}
impl<A: Ord + Clone, F: Fn(&Set<A>) -> Set<A>> Expression for Mu<A, F> {
    type Item = A;
    fn properties(&self) -> Properties {
        Properties {
            unique: true,
            ascending: true,
            complete: false,
        }
    }
    fn describe(&self, b: &mut Builder) -> usize {
        b.add(Kind::Mu(self.body.additive), self.properties(), vec![])
    }
    fn visit(&self, run: &mut Execution, emit: impl FnMut(A)) {
        let action = run.action();
        self.evaluate(self.body.additive && (run.optimized || action == Some(Action::DeltaMu)))
            .into_iter()
            .for_each(emit)
    }
}
/// Same operator for the catalog's indexed edge relation. Its universe
/// includes every target and the seed by construction.
pub(super) fn closure<A: Ord + Clone, F: Fn(&Set<A>) -> Set<A>>(
    domain: Set<A>,
    seed: A,
    body: Rule<A, A, F>,
    delta: bool,
) -> Set<A> {
    let m = Mu {
        domain,
        seed: [seed].into(),
        body,
    };
    m.evaluate(delta && m.body.additive)
}

fn greatest<A: Ord + Clone>(mut current: Set<A>, eval: &impl Fn(&Set<A>) -> Set<A>) -> Set<A> {
    // Starting at the cap, monotonicity makes each image a subset
    // of the previous one. A strict change removes at least one row.
    loop {
        let next = eval(&current);
        let n = current.len();
        current.retain(|x| next.contains(x));
        if current.len() == n {
            return current;
        }
    }
}
fn complement<A: Ord + Clone>(u: &Set<A>, x: &Set<A>) -> Set<A> {
    u.difference(x).cloned().collect()
}
fn dual_step<A: Ord + Clone>(u: &Set<A>, x: &Set<A>, eval: &impl Fn(&Set<A>) -> Set<A>) -> Set<A> {
    complement(u, &eval(&complement(u, x)))
}
impl<A: Ord + Clone, F: Fn(&Set<A>) -> Set<A>> Rule<A, A, F> {
    /// Relative dual X ↦ U ∖ F(U ∖ X). Complement occurs twice,
    /// preserving monotonicity but not necessarily additivity.
    pub fn dual(self, domain: Set<A>) -> Rule<A, A, impl Fn(&Set<A>) -> Set<A>> {
        rule(move |x| dual_step(&domain, x, &self.eval), false)
    }
}
impl<A: Ord, B: Ord + Clone, F: Fn(&Set<A>) -> Set<B>> Rule<A, B, F> {
    /// Use the preceding result, clipped to U, as the seed of an inner μ.
    pub fn least<G: Fn(&Set<B>) -> Set<B>>(
        self,
        domain: Set<B>,
        body: Rule<B, B, G>,
    ) -> Rule<A, B, impl Fn(&Set<A>) -> Set<B>> {
        rule(
            move |x| {
                let mut seed = (self.eval)(x);
                seed.retain(|v| domain.contains(v));
                least(&domain, &seed, &body.eval, false)
            },
            false,
        )
    }
    /// Use the preceding result, clipped to U, as the cap of an inner ν.
    pub fn greatest<G: Fn(&Set<B>) -> Set<B>>(
        self,
        domain: Set<B>,
        body: Rule<B, B, G>,
    ) -> Rule<A, B, impl Fn(&Set<A>) -> Set<B>> {
        rule(
            move |x| {
                let mut cap = (self.eval)(x);
                cap.retain(|v| domain.contains(v));
                greatest(cap, &body.eval)
            },
            false,
        )
    }
}
struct Nu<A, F> {
    domain: Set<A>,
    body: Rule<A, A, F>,
}
/// Greatest X = U ∩ body(X). Output is ascending and duplicate-free.
pub fn nu<A: Ord + Clone, F: Fn(&Set<A>) -> Set<A>>(
    domain: Set<A>,
    body: Rule<A, A, F>,
) -> Plan<impl Expression<Item = A>> {
    Plan(Nu { domain, body })
}
impl<A: Ord + Clone, F: Fn(&Set<A>) -> Set<A>> Expression for Nu<A, F> {
    type Item = A;
    fn properties(&self) -> Properties {
        Properties {
            unique: true,
            ascending: true,
            complete: false,
        }
    }
    fn describe(&self, b: &mut Builder) -> usize {
        b.add(Kind::Nu, self.properties(), vec![])
    }
    fn visit(&self, run: &mut Execution, emit: impl FnMut(A)) {
        let u = &self.domain;
        let result = if run.action() == Some(Action::DualNu) {
            let excluded = least(u, &Set::new(), &|x| dual_step(u, x, &self.body.eval), false);
            complement(u, &excluded)
        } else {
            greatest(u.clone(), &self.body.eval)
        };
        result.into_iter().for_each(emit)
    }
}
