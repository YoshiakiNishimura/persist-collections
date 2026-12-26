//! Recursive inference on uniform rows. Logical attribute IDs survive
//! projection; a new join occurrence always receives disjoint IDs.
use super::super::laws::Properties;
use super::*;
pub mod analysis;
pub mod domain;
pub mod fixed;
use analysis::{Cardinality, Transfer};
use domain::{Inclusion, Interval, Product, Reads, Reduced};

#[derive(Clone)]
pub struct Inferred<T> {
    cols: Vec<usize>,
    ranges: Vec<Option<(T, T)>>,
    fds: Vec<FunctionalDependency>,
    keys: Vec<Support>,
    // One entry per source occurrence, including self joins.
    origins: Vec<(usize, Vec<usize>)>,
    card: Cardinality,
    links: BTreeSet<Inclusion>,
    reads: BTreeSet<Reads>,
}
impl<T: Ord + Clone> Inferred<T> {
    pub fn unknown(width: usize) -> Self {
        Self {
            cols: (0..width).collect(),
            ranges: vec![None; width],
            fds: vec![],
            keys: vec![],
            origins: vec![],
            links: BTreeSet::new(),
            reads: BTreeSet::new(),
            card: Cardinality::TOP,
        }
    }
    /// Logical IDs are scoped to this operator, including hidden witnesses.
    pub fn logical_columns(&self) -> &[usize] {
        &self.cols
    }
    pub fn reduced(&self) -> Reduced<T> {
        let mut p = Product::top();
        p.card = self.card;
        p.keys.0.extend(self.keys.iter().cloned());
        p.fds.0.extend(self.fds.iter().cloned());
        p.inclusions.0 = self.links.clone();
        p.supports.0 = self.reads.clone();
        for (i, b) in self.ranges.iter().enumerate() {
            if let Some((l, h)) = b {
                p.ranges
                    .constrain(i, Interval::closed(l.clone(), h.clone()));
            }
        }
        p.reduce()
    }
    fn normalize(mut self) -> Self {
        let p = self.reduced().into_inner();
        self.card = p.card;
        self.keys = p.keys.0.into_iter().collect();
        self.fds = p.fds.0.into_iter().collect();
        for (i, b) in self.ranges.iter_mut().enumerate() {
            *b = p
                .ranges
                .get(i)
                .endpoints()
                .map(|(l, h)| (l.clone(), h.clone()));
        }
        self
    }
    pub fn cardinality(&self) -> Cardinality {
        if self.unique(&[]) {
            self.card.meet(Cardinality::AT_MOST_ONE)
        } else {
            self.card
        }
    }
    pub fn width(&self) -> usize {
        self.cols.len()
    }
    pub fn known_empty(&self) -> bool {
        self.cardinality() == Cardinality::EMPTY
    }
    fn id(&self, i: usize) -> Result<usize, SchemaError> {
        self.cols.get(i).copied().ok_or(SchemaError::Column(i))
    }
    pub fn bounds(&self, i: usize) -> Result<Option<&(T, T)>, SchemaError> {
        Ok(self.ranges[self.id(i)?].as_ref())
    }
    fn ids(&self, cols: &[usize]) -> Result<Vec<usize>, SchemaError> {
        cols.iter().map(|&i| self.id(i)).collect()
    }
    fn determine(&mut self, determinant: Support, dependent: Support) {
        self.fds.push(FunctionalDependency {
            determinant,
            dependent,
        })
    }
    fn close(&self, mut known: Support) -> Support {
        loop {
            let before = known.len();
            for f in &self.fds {
                if f.determinant.is_subset(&known) {
                    known.extend(&f.dependent)
                }
            }
            if known.len() == before {
                return known;
            }
        }
    }
    pub fn determines(&self, from: &[usize], to: &[usize]) -> Result<bool, SchemaError> {
        let known = self.close(self.ids(from)?.into_iter().collect());
        Ok(self.ids(to)?.iter().all(|i| known.contains(i)))
    }
    fn unique(&self, ids: &[usize]) -> bool {
        let known = self.close(ids.iter().copied().collect());
        self.card.refines(Cardinality::AT_MOST_ONE) || self.keys.iter().any(|k| k.is_subset(&known))
    }
    pub fn is_unique(&self, cols: &[usize]) -> Result<bool, SchemaError> {
        Ok(self.unique(&self.ids(cols)?))
    }
    fn tighten(&mut self, id: usize, lo: T, hi: T) {
        let (l, h) = match self.ranges[id].take() {
            Some((a, b)) => (a.max(lo), b.min(hi)),
            None => (lo, hi),
        };
        if l > h {
            self.card = self.card.meet(Cardinality::EMPTY)
        }
        if l == h {
            self.determine(Support::new(), [id].into())
        }
        self.ranges[id] = Some((l, h));
    }
    fn add_key(&mut self, k: Support) {
        self.determine(k.clone(), (0..self.ranges.len()).collect());
        self.keys.push(k)
    }
    fn fresh(&mut self) -> usize {
        let i = self.ranges.len();
        self.ranges.push(None);
        i
    }
    fn merge(&mut self, other: &Self) {
        let n = self.ranges.len();
        let shift = |s: &Support| s.iter().map(|i| i + n).collect::<Support>();
        self.cols.extend(other.cols.iter().map(|i| i + n));
        self.ranges.extend(other.ranges.iter().cloned());
        for f in &other.fds {
            self.determine(shift(&f.determinant), shift(&f.dependent))
        }
        for (t, v) in &other.origins {
            self.origins.push((*t, v.iter().map(|i| i + n).collect()))
        }
        for link in &other.links {
            self.links.insert(Inclusion(
                link.0.iter().map(|(x, y)| (x + n, y + n)).collect(),
            ));
        }
        for read in &other.reads {
            self.reads.insert(Reads {
                inputs: shift(&read.inputs),
                output: read.output + n,
            });
        }
        let left = std::mem::take(&mut self.keys);
        for a in left {
            for b in &other.keys {
                self.keys.push(a.union(&shift(b)).copied().collect())
            }
        }
    }
}

type Step<'a, T> = Box<dyn Fn(T, &[T]) -> T + 'a>;
pub struct Flow<'a, T> {
    catalog: &'a Catalog<'a, T>,
    facts: Inferred<T>,
    op: Op<'a, T>,
}
enum Op<'a, T> {
    Scan(usize, &'a [Vec<T>]),
    Reach(fixed::Reach<'a, T>),
    Filter(Box<Flow<'a, T>>, Predicate<'a, T>),
    Range(Box<Flow<'a, T>>, usize, T, T, bool),
    Map(Box<Flow<'a, T>>, Vec<Scalar<'a, T>>, bool),
    Join(
        Box<Flow<'a, T>>,
        Box<Flow<'a, T>>,
        Vec<usize>,
        Vec<usize>,
        bool,
    ),
    Groups(Box<Flow<'a, T>>, Vec<usize>, T, Step<'a, T>, bool),
    Fold(Box<Flow<'a, T>>, T, Step<'a, T>),
    Distinct(Box<Flow<'a, T>>),
}
impl<'a, T: Clone + Ord> Catalog<'a, T> {
    pub fn query<'b>(&'b self, table: usize) -> Result<Flow<'b, T>, SchemaError> {
        let t = self.table(table)?;
        let cols: Vec<_> = (0..t.width).collect();
        let mut facts = Inferred {
            cols: cols.clone(),
            ranges: vec![None; t.width],
            fds: t.dependencies.clone(),
            keys: vec![],
            origins: vec![(table, cols)],
            links: BTreeSet::new(),
            reads: BTreeSet::new(),
            card: Cardinality::of(t.rows.len()),
        };
        for k in &t.keys {
            facts.add_key(k.clone())
        }
        for (i, range) in facts.ranges.iter_mut().enumerate() {
            *range = self.bounds(table, i)?.cloned()
        }
        Ok(Flow {
            catalog: self,
            facts: facts.normalize(),
            op: Op::Scan(table, t.rows),
        })
    }
}
impl<'a, T: Clone + Ord> Flow<'a, T> {
    pub fn inferred(&self) -> &Inferred<T> {
        &self.facts
    }
    pub fn plan(self) -> Plan<Self> {
        Plan(self)
    }
    fn wrap(self, facts: Inferred<T>, op: impl FnOnce(Box<Self>) -> Op<'a, T>) -> Self {
        Self {
            catalog: self.catalog,
            facts,
            op: op(Box::new(self)),
        }
    }
    pub fn restrict(self, p: Predicate<'a, T>) -> Result<Self, SchemaError> {
        p.validate(self.facts.width())?;
        let facts = analysis::restrict().run(self.facts.clone())?;
        Ok(self.wrap(facts, |x| Op::Filter(x, p)))
    }
    pub fn restrict_range(self, i: usize, l: T, h: T) -> Result<Self, SchemaError> {
        let all = self
            .facts
            .bounds(i)?
            .is_some_and(|(a, b)| l <= *a && *b <= h);
        let facts = analysis::range(i, l.clone(), h.clone()).run(self.facts.clone())?;
        Ok(self.wrap(facts, |x| Op::Range(x, i, l, h, all)))
    }
    pub fn map(self, fs: Vec<Scalar<'a, T>>) -> Result<Self, SchemaError> {
        let facts = analysis::map(&fs).run(self.facts.clone())?;
        let skip = matches!(&self.op, Op::Join(x, _, _, _, true)
            if fs.iter().all(|f| f.support.iter().all(|&i| i < x.facts.width())));
        Ok(self.wrap(facts, |x| Op::Map(x, fs, skip)))
    }
    pub fn join(self, r: Self, lcols: &[usize], rcols: &[usize]) -> Result<Self, SchemaError> {
        if !std::ptr::eq(self.catalog, r.catalog) {
            return Err(SchemaError::DifferentCatalog);
        }
        if lcols.len() != rcols.len() {
            return Err(SchemaError::KeyArity);
        }
        let l = self.facts.ids(lcols)?;
        let right = r.facts.ids(rcols)?;
        let mut exact = false;
        if let Op::Scan(t, _) = &r.op
            && r.facts.unique(&right)
        {
            for (src, ids) in &self.facts.origins {
                if let Some(v) = l
                    .iter()
                    .map(|i| ids.iter().position(|j| j == i))
                    .collect::<Option<Vec<_>>>()
                {
                    exact |= self
                        .catalog
                        .included(&Columns(*src, v), &Columns(*t, rcols.to_vec()))?;
                }
            }
        }
        let facts = analysis::join(lcols, rcols).run((self.facts.clone(), r.facts.clone()))?;
        Ok(self.wrap(facts, |x| {
            Op::Join(x, Box::new(r), lcols.to_vec(), rcols.to_vec(), exact)
        }))
    }
    pub fn distinct(self) -> Self {
        let facts = analysis::distinct()
            .run(self.facts.clone())
            .expect("infallible distinct");
        self.wrap(facts, Op::Distinct)
    }
    /// Ordered group keys followed by one folded value per nonempty group.
    pub fn group_by(
        self,
        cols: &[usize],
        init: T,
        step: impl Fn(T, &[T]) -> T + 'a,
    ) -> Result<Self, SchemaError> {
        let unique = self.facts.is_unique(cols)?;
        let facts = analysis::group_by(cols).run(self.facts.clone())?;
        Ok(self.wrap(facts, |x| {
            Op::Groups(x, cols.to_vec(), init, Box::new(step), unique)
        }))
    }
    /// A global fold emits one row, including on empty input.
    pub fn fold(self, init: T, step: impl Fn(T, &[T]) -> T + 'a) -> Self {
        let facts = analysis::fold()
            .run(self.facts.clone())
            .expect("infallible fold");
        self.wrap(facts, |x| Op::Fold(x, init, Box::new(step)))
    }
}
fn project<T: Clone>(row: &[T], cols: &[usize]) -> Vec<T> {
    cols.iter().map(|&i| row[i].clone()).collect()
}
impl<T: Clone + Ord> Expression for Flow<'_, T> {
    type Item = Vec<T>;
    fn properties(&self) -> Properties {
        Properties {
            unique: self.facts.unique(&self.facts.cols),
            ..Properties::default()
        }
    }
    fn describe(&self, b: &mut Builder) -> usize {
        let (kind, children) = match &self.op {
            Op::Scan(..) => (Kind::Source, vec![]),
            Op::Reach(_) => (Kind::Mu(true), vec![]),
            Op::Filter(x, _) => (Kind::AttributeFilter(0), vec![x.describe(b)]),
            Op::Range(x, _, _, _, all) => (
                Kind::Range(*all, self.facts.known_empty()),
                vec![x.describe(b)],
            ),
            Op::Map(x, _, skip) => (
                if *skip {
                    Kind::ProjectLookup
                } else {
                    Kind::AttributeMap
                },
                vec![x.describe(b)],
            ),
            Op::Join(l, r, ..) => (Kind::AttributeJoin, vec![l.describe(b), r.describe(b)]),
            Op::Groups(x, _, _, _, unique) => (Kind::KeyGroups(*unique), vec![x.describe(b)]),
            Op::Fold(x, ..) => (Kind::Fold, vec![x.describe(b)]),
            Op::Distinct(x) => (Kind::Distinct, vec![x.describe(b)]),
        };
        b.add(kind, self.properties(), children)
    }
    fn visit(&self, run: &mut Execution, mut emit: impl FnMut(Self::Item)) {
        use super::super::collect;
        let action = if matches!(self.op, Op::Scan(..)) {
            None
        } else {
            run.action()
        };
        match &self.op {
            Op::Scan(_, xs) => xs.iter().cloned().for_each(emit),
            Op::Reach(q) => q
                .execute(action != Some(Action::Written))
                .into_iter()
                .map(|x| vec![x])
                .for_each(emit),
            Op::Filter(x, p) => collect(x.as_ref(), run)
                .into_iter()
                .filter(|r| p.read(r))
                .for_each(emit),
            Op::Range(x, i, l, h, _) => {
                if action != Some(Action::EmptyRange) {
                    collect(x.as_ref(), run)
                        .into_iter()
                        .filter(|r| {
                            action == Some(Action::SkipRange) || (*l <= r[*i] && r[*i] <= *h)
                        })
                        .for_each(emit)
                }
            }
            Op::Map(x, fs, _) => {
                let child = match (&x.op, action) {
                    (Op::Join(l, ..), Some(Action::SkipJoin)) => l,
                    _ => x,
                };
                for r in collect(child.as_ref(), run) {
                    emit(fs.iter().map(|f| f.read(&r)).collect())
                }
            }
            Op::Join(l, r, a, b, _) => {
                let xs = collect(l.as_ref(), run);
                let ys = collect(r.as_ref(), run);
                for x in xs {
                    for y in &ys {
                        if a.iter().zip(b).all(|(&i, &j)| x[i] == y[j]) {
                            emit([x.as_slice(), y.as_slice()].concat())
                        }
                    }
                }
            }
            Op::Distinct(x) => {
                let mut seen = BTreeSet::new();
                for r in collect(x.as_ref(), run) {
                    if action == Some(Action::SkipDistinct) || seen.insert(r.clone()) {
                        emit(r)
                    }
                }
            }
            Op::Fold(x, init, step) => emit(vec![
                collect(x.as_ref(), run)
                    .iter()
                    .fold(init.clone(), |a, r| step(a, r)),
            ]),
            Op::Groups(x, cols, init, step, _) => {
                let mut xs = collect(x.as_ref(), run);
                if action == Some(Action::SingletonGroups) {
                    xs.sort_by_cached_key(|r| project(r, cols));
                    for r in xs {
                        let mut k = project(&r, cols);
                        k.push(step(init.clone(), &r));
                        emit(k)
                    }
                } else {
                    for (mut k, rows) in crate::group_by(xs, |r| project(r, cols)).into_groups() {
                        k.push(rows.iter().fold(init.clone(), |a, r| step(a, r)));
                        emit(k)
                    }
                }
            }
        }
    }
}
