//! Recursive inference on uniform rows. Logical attribute IDs survive
//! projection; a new join occurrence always receives disjoint IDs.
use super::super::laws::Properties;
use super::*;

#[derive(Clone)]
pub struct Inferred<T> {
    cols: Vec<usize>,
    ranges: Vec<Option<(T, T)>>,
    fds: Vec<FunctionalDependency>,
    keys: Vec<Support>,
    // One entry per source occurrence, including self joins.
    origins: Vec<(usize, Vec<usize>)>,
    empty: bool,
}
impl<T: Ord + Clone> Inferred<T> {
    pub fn width(&self) -> usize {
        self.cols.len()
    }
    pub fn known_empty(&self) -> bool {
        self.empty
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
        self.empty || self.keys.iter().any(|k| k.is_subset(&known))
    }
    pub fn is_unique(&self, cols: &[usize]) -> Result<bool, SchemaError> {
        Ok(self.unique(&self.ids(cols)?))
    }
    fn tighten(&mut self, id: usize, lo: T, hi: T) {
        let (l, h) = match self.ranges[id].take() {
            Some((a, b)) => (a.max(lo), b.min(hi)),
            None => (lo, hi),
        };
        self.empty |= l > h;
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
        let left = std::mem::take(&mut self.keys);
        for a in left {
            for b in &other.keys {
                self.keys.push(a.union(&shift(b)).copied().collect())
            }
        }
        self.empty |= other.empty;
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
            empty: t.rows.is_empty(),
        };
        for k in &t.keys {
            facts.add_key(k.clone())
        }
        for (i, range) in facts.ranges.iter_mut().enumerate() {
            *range = self.bounds(table, i)?.cloned()
        }
        Ok(Flow {
            catalog: self,
            facts,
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
        Ok(self.unchanged(|x| Op::Filter(x, p)))
    }
    fn unchanged(self, op: impl FnOnce(Box<Self>) -> Op<'a, T>) -> Self {
        let facts = self.facts.clone();
        self.wrap(facts, op)
    }
    pub fn restrict_range(self, i: usize, l: T, h: T) -> Result<Self, SchemaError> {
        let mut facts = self.facts.clone();
        let id = facts.id(i)?;
        let all = facts.ranges[id]
            .as_ref()
            .is_some_and(|(a, b)| l <= *a && *b <= h);
        facts.tighten(id, l.clone(), h.clone());
        Ok(self.wrap(facts, |x| Op::Range(x, i, l, h, all)))
    }
    pub fn map(self, fs: Vec<Scalar<'a, T>>) -> Result<Self, SchemaError> {
        let mut facts = self.facts.clone();
        let mut cols = vec![];
        for f in &fs {
            f.validate(self.facts.width())?;
            cols.push(if let Some(i) = f.direct {
                self.facts.cols[i]
            } else {
                let id = facts.fresh();
                facts.determine(
                    f.support.iter().map(|&i| self.facts.cols[i]).collect(),
                    [id].into(),
                );
                id
            })
        }
        facts.cols = cols;
        let skip = matches!(&self.op,Op::Join(x,_,_,_,true) if fs.iter().all(|f|f.support.iter().all(|&i|i<x.facts.width())));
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
        let mut facts = self.facts.clone();
        let n = facts.ranges.len();
        facts.merge(&r.facts);
        for (&a, b) in l.iter().zip(right) {
            let b = b + n;
            facts.determine([a].into(), [b].into());
            facts.determine([b].into(), [a].into());
            if let Some((lo, hi)) = facts.ranges[a].clone() {
                facts.tighten(b, lo, hi)
            }
            if let Some((lo, hi)) = facts.ranges[b].clone() {
                facts.tighten(a, lo, hi)
            }
        }
        Ok(self.wrap(facts, |x| {
            Op::Join(x, Box::new(r), lcols.to_vec(), rcols.to_vec(), exact)
        }))
    }
    pub fn distinct(self) -> Self {
        let mut facts = self.facts.clone();
        // Hidden attributes need not agree across equal visible rows. Keep
        // just the first occurrence and its witnesses.
        facts.add_key(facts.cols.iter().copied().collect());
        self.wrap(facts, Op::Distinct)
    }
    /// Ordered group keys followed by one folded value per nonempty group.
    pub fn group_by(
        self,
        cols: &[usize],
        init: T,
        step: impl Fn(T, &[T]) -> T + 'a,
    ) -> Result<Self, SchemaError> {
        let mut facts = self.facts.clone();
        let keys = facts.ids(cols)?;
        let unique = facts.unique(&keys);
        facts.cols = keys.clone();
        let id = facts.fresh();
        facts.cols.push(id);
        facts.keys.clear();
        facts.add_key(keys.into_iter().collect());
        Ok(self.wrap(facts, |x| {
            Op::Groups(x, cols.to_vec(), init, Box::new(step), unique)
        }))
    }
    /// A global fold emits one row, including on empty input.
    pub fn fold(self, init: T, step: impl Fn(T, &[T]) -> T + 'a) -> Self {
        let mut facts = Inferred {
            cols: vec![0],
            ranges: vec![None],
            keys: vec![],
            fds: vec![],
            origins: vec![],
            empty: false,
        };
        facts.add_key(Support::new());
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
            Op::Filter(x, _) => (Kind::AttributeFilter(0), vec![x.describe(b)]),
            Op::Range(x, _, _, _, all) => {
                (Kind::Range(*all, self.facts.empty), vec![x.describe(b)])
            }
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
