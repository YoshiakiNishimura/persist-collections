use super::*;
use laws::Dependency;

#[doc(hidden)]
pub trait JoinOps<A, B> {
    fn matches(&self, a: &A, b: &B) -> bool;
    fn run(&self, x: Vec<A>, y: Vec<B>, run: &mut Execution, action: Option<Action>)
    -> Vec<(A, B)>;
}
impl<A, B, K: Eq, L: Fn(&A) -> K, R: Fn(&B) -> K, F> JoinOps<A, B> for (L, R, F)
where
    F: Fn(&L, &R, Vec<A>, Vec<B>, &mut Execution, Option<Action>) -> Vec<(A, B)>,
{
    fn matches(&self, a: &A, b: &B) -> bool {
        (self.0)(a) == (self.1)(b)
    }
    fn run(
        &self,
        x: Vec<A>,
        y: Vec<B>,
        run: &mut Execution,
        action: Option<Action>,
    ) -> Vec<(A, B)> {
        (self.2)(&self.0, &self.1, x, y, run, action)
    }
}

pub struct Combine<L, R, F>(pub(super) L, pub(super) R, pub(super) F, pub(super) bool);
impl<L: Expression, R: Expression, F: JoinOps<L::Item, R::Item>> Expression for Combine<L, R, F> {
    type Item = (L::Item, R::Item);
    fn visit(&self, run: &mut Execution, emit: impl FnMut(Self::Item)) {
        let action = run.action();
        self.2
            .run(collect(&self.0, run), collect(&self.1, run), run, action)
            .into_iter()
            .for_each(emit)
    }
    fn describe(&self, b: &mut Builder) -> usize {
        let l = self.0.describe(b);
        let r = self.1.describe(b);
        b.add(Kind::Join(self.3), self.properties(), vec![l, r])
    }
}

#[doc(hidden)]
pub trait Local<A, B> {
    fn test(&self, a: &A, b: &B) -> bool;
    fn prune(&self, x: &mut Vec<A>, y: &mut Vec<B>);
}
impl<A, B, P: Fn(&A) -> bool> Local<A, B> for Dependency<true, P> {
    fn test(&self, a: &A, _: &B) -> bool {
        (self.0)(a)
    }
    fn prune(&self, x: &mut Vec<A>, _: &mut Vec<B>) {
        x.retain(&self.0)
    }
}
impl<A, B, P: Fn(&B) -> bool> Local<A, B> for Dependency<false, P> {
    fn test(&self, _: &A, b: &B) -> bool {
        (self.0)(b)
    }
    fn prune(&self, _: &mut Vec<A>, y: &mut Vec<B>) {
        y.retain(&self.0)
    }
}
struct Selection<J, D>(J, D);
impl<L: Expression, R: Expression, F: JoinOps<L::Item, R::Item>, const LEFT: bool, P> Expression
    for Selection<Combine<L, R, F>, Dependency<LEFT, P>>
where
    Dependency<LEFT, P>: Local<L::Item, R::Item>,
{
    type Item = (L::Item, R::Item);
    fn describe(&self, b: &mut Builder) -> usize {
        let j = self.0.describe(b);
        b.add(Kind::Local(LEFT), self.properties(), vec![j])
    }
    fn visit(&self, run: &mut Execution, emit: impl FnMut(Self::Item)) {
        let j = &self.0;
        if matches!(run.action(), Some(Action::PushLeft | Action::PushRight)) {
            let mut x = collect(&j.0, run);
            let mut y = collect(&j.1, run);
            self.1.prune(&mut x, &mut y);
            j.2.run(x, y, run, None).into_iter().for_each(emit)
        } else {
            collect(j, run)
                .into_iter()
                .filter(|(a, b)| self.1.test(a, b))
                .for_each(emit)
        }
    }
}

type Triple<A, B, C> = ((A, B), C);
struct Chain<J, T, P, Q>(J, T, P, Q);
impl<
    L: Expression,
    R: Expression,
    T: Expression,
    F: JoinOps<L::Item, R::Item>,
    K: Eq,
    P: Fn(&R::Item) -> K,
    Q: Fn(&T::Item) -> K,
> Expression for Chain<Combine<L, R, F>, T, P, Q>
where
    L::Item: Clone,
    R::Item: Clone,
    T::Item: Clone,
{
    type Item = Triple<L::Item, R::Item, T::Item>;
    fn describe(&self, b: &mut Builder) -> usize {
        let j = self.0.describe(b);
        let t = self.1.describe(b);
        b.add(Kind::Chain, self.properties(), vec![j, t])
    }
    fn visit(&self, run: &mut Execution, emit: impl FnMut(Self::Item)) {
        let j = &self.0;
        if run.action() == Some(Action::Reassociate) {
            let x = collect(&j.0, run);
            let y = collect(&j.1, run);
            let z = collect(&self.1, run);
            run.report
                .joins
                .extend([(JoinStrategy::NestedLoop, None); 2]);
            let yz: Vec<_> = crate::join(y, z, |b, c| (self.2)(b) == (self.3)(c)).collect();
            crate::join(x, yz, |a, (b, _)| j.2.matches(a, b))
                .map(|(a, (b, c))| ((a, b), c))
                .for_each(emit)
        } else {
            let xy = collect(j, run);
            let z = collect(&self.1, run);
            run.report.joins.push((JoinStrategy::NestedLoop, None));
            crate::join(xy, z, |(_, b), c| (self.2)(b) == (self.3)(c)).for_each(emit)
        }
    }
}

impl<L: Expression, R: Expression, F: JoinOps<L::Item, R::Item>> Plan<Combine<L, R, F>> {
    /// The predicate receives only the selected input, including unmatched rows.
    pub fn restrict_on<const LEFT: bool, P>(
        self,
        p: Dependency<LEFT, P>,
    ) -> Plan<impl Expression<Item = (L::Item, R::Item)>>
    where
        Dependency<LEFT, P>: Local<L::Item, R::Item>,
    {
        Plan(Selection(self.0, p))
    }
    /// A second edge from the middle input enables A ⋈ (B ⋈ C).
    pub fn join_on<T: Expression, K: Eq>(
        self,
        t: Plan<T>,
        p: Dependency<false, impl Fn(&R::Item) -> K>,
        q: impl Fn(&T::Item) -> K,
    ) -> Plan<impl Expression<Item = Triple<L::Item, R::Item, T::Item>>>
    where
        L::Item: Clone,
        R::Item: Clone,
        T::Item: Clone,
    {
        Plan(Chain(self.0, t.0, p.0, q))
    }
}
