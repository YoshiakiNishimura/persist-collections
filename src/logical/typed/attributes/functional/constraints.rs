//! Validated constraints on one immutable family of snapshots.
use super::*;

/// Table index and ordered projection. Order matters for inclusion.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Columns(pub usize, pub Vec<usize>);
pub enum Constraint<T> {
    Functional {
        table: usize,
        from: Vec<usize>,
        to: Vec<usize>,
    },
    Unique(Columns),
    Included(Columns, Columns),
    Range {
        table: usize,
        column: usize,
        low: T,
        high: T,
    },
}
type Cell = (usize, usize);
pub struct Catalog<'a, T> {
    tables: Vec<CheckedRows<'a, T>>,
    edges: BTreeSet<(Columns, Columns)>,
    bounds: BTreeMap<Cell, (T, T)>,
}
fn intersect<T: Ord>(bounds: &mut BTreeMap<Cell, (T, T)>, cell: Cell, (low, high): (T, T)) -> bool {
    if let Some((l, h)) = bounds.get_mut(&cell) {
        let changed = low > *l || high < *h;
        if low > *l {
            *l = low
        }
        if high < *h {
            *h = high
        }
        changed
    } else {
        bounds.insert(cell, (low, high));
        true
    }
}
impl<'a, T: Ord + Clone> Catalog<'a, T> {
    pub fn table(&self, id: usize) -> Result<&CheckedRows<'a, T>, SchemaError> {
        self.tables.get(id).ok_or(SchemaError::Table(id))
    }
    fn check(&self, c: &Columns) -> Result<&CheckedRows<'a, T>, SchemaError> {
        let t = self.table(c.0)?;
        t.validate(&c.1)?;
        Ok(t)
    }
    pub fn new(
        inputs: Vec<(usize, &'a [Vec<T>])>,
        rules: impl IntoIterator<Item = Constraint<T>>,
    ) -> Result<Self, SchemaError> {
        let tables = inputs
            .into_iter()
            .map(|(w, x)| CheckedRows::new(w, x))
            .collect::<Result<_, _>>()?;
        let mut c = Self {
            tables,
            edges: BTreeSet::new(),
            bounds: BTreeMap::new(),
        };
        for rule in rules {
            match rule {
                Constraint::Functional { table, from, to } => {
                    let t = c.table(table)?;
                    let checked = CheckedRows::new(t.width, t.rows)?.with_fd(&from, &to)?;
                    c.tables[table].dependencies.extend(checked.dependencies);
                }
                Constraint::Unique(k) => {
                    let t = c.check(&k)?;
                    let checked = CheckedRows::new(t.width, t.rows)?.with_key(&k.1)?;
                    c.tables[k.0].keys.extend(checked.keys);
                }
                Constraint::Range {
                    table,
                    column,
                    low,
                    high,
                } => {
                    let t = c.table(table)?;
                    t.validate(&[column])?;
                    if low > high || t.rows.iter().any(|x| x[column] < low || x[column] > high) {
                        return Err(SchemaError::InvalidRange);
                    }
                    intersect(&mut c.bounds, (table, column), (low, high));
                }
                Constraint::Included(a, b) => {
                    let x = c.check(&a)?;
                    let y = c.check(&b)?;
                    if a.1.len() != b.1.len() {
                        return Err(SchemaError::KeyArity);
                    }
                    let values: BTreeSet<_> = y.rows.iter().map(|r| key(r, &b.1)).collect();
                    if !x.rows.iter().all(|r| values.contains(&key(r, &a.1))) {
                        return Err(SchemaError::InvalidInclusion);
                    }
                    c.edges.insert((a, b));
                }
            }
        }
        // Endpoints come from a finite input and only tighten, even on cycles.
        loop {
            let mut changed = false;
            for (a, b) in &c.edges {
                for (&i, &j) in a.1.iter().zip(&b.1) {
                    if let Some(range) = c.bounds.get(&(b.0, j)).cloned() {
                        changed |= intersect(&mut c.bounds, (a.0, i), range);
                    }
                }
            }
            if !changed {
                break;
            }
        }
        for (&(table, col), (low, high)) in &c.bounds {
            if low == high {
                c.tables[table].dependencies.push(FunctionalDependency {
                    determinant: Support::new(),
                    dependent: [col].into(),
                })
            }
        }
        Ok(c)
    }
    /// Reachability of an ordered projection. Independent unary inclusions
    /// never imply inclusion of a tuple.
    pub fn included(&self, from: &Columns, to: &Columns) -> Result<bool, SchemaError> {
        self.check(from)?;
        self.check(to)?;
        let mut pending = vec![from.clone()];
        let mut seen = BTreeSet::new();
        while let Some(at) = pending.pop() {
            if &at == to {
                return Ok(true);
            }
            if seen.insert(at.clone()) {
                for (a, b) in &self.edges {
                    if a == &at {
                        pending.push(b.clone())
                    }
                }
            }
        }
        Ok(false)
    }
    pub fn bounds(&self, table: usize, column: usize) -> Result<Option<&(T, T)>, SchemaError> {
        self.table(table)?.validate(&[column])?;
        Ok(self.bounds.get(&(table, column)))
    }
    pub fn join_project(
        &self,
        l: &Columns,
        r: &Columns,
        fields: Vec<Scalar<'a, T>>,
    ) -> Result<Plan<impl Expression<Item = Vec<T>> + use<'a, T>>, SchemaError> {
        let coverage = self.included(l, r)?;
        self.table(l.0)?
            .lookup(self.table(r.0)?, &l.1, &r.1, fields, Some(coverage))
    }
    pub fn restrict_range(
        &self,
        table: usize,
        column: usize,
        low: T,
        high: T,
    ) -> Result<Plan<impl Expression<Item = Vec<T>> + use<'a, T>>, SchemaError> {
        let bounds = self.bounds(table, column)?;
        let all = bounds.is_some_and(|(l, h)| low <= *l && *h <= high);
        let none = low > high || bounds.is_some_and(|(l, h)| l > h || *h < low || high < *l);
        Ok(Plan(Interval {
            rows: self.table(table)?.rows,
            column,
            low,
            high,
            all,
            none,
        }))
    }
}
struct Interval<'a, T> {
    rows: &'a [Vec<T>],
    column: usize,
    low: T,
    high: T,
    all: bool,
    none: bool,
}
impl<T: Clone + Ord> Expression for Interval<'_, T> {
    type Item = Vec<T>;
    fn describe(&self, b: &mut Builder) -> usize {
        b.add(Kind::Range(self.all, self.none), self.properties(), vec![])
    }
    fn visit(&self, run: &mut Execution, emit: impl FnMut(Self::Item)) {
        match run.action() {
            Some(Action::EmptyRange) => (),
            Some(Action::SkipRange) => self.rows.iter().cloned().for_each(emit),
            _ => self
                .rows
                .iter()
                .filter(|r| self.low <= r[self.column] && r[self.column] <= self.high)
                .cloned()
                .for_each(emit),
        }
    }
}
