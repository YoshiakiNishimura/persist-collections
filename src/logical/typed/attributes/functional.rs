//! Snapshot-local constraints. A dependency determines values, a key
//! identifies occurrences. Only the latter can rule out duplicate rows.
use super::*;
mod constraints;
use crate::logical::typed::laws::Properties;
pub use constraints::{Catalog, Columns, Constraint};
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct FunctionalDependency {
    pub determinant: Support,
    pub dependent: Support,
}

pub struct CheckedRows<'a, T> {
    pub(super) rows: &'a [Vec<T>],
    pub(super) width: usize,
    pub(super) dependencies: Vec<FunctionalDependency>,
    pub(super) keys: Vec<Support>,
}
fn key<T: Clone>(row: &[T], cols: &[usize]) -> Vec<T> {
    cols.iter().map(|&i| row[i].clone()).collect()
}
fn select<'a, T>(row: &'a [T], cols: &Support) -> Vec<&'a T> {
    cols.iter().map(|&i| &row[i]).collect()
}
impl<'a, T: Ord + Clone> CheckedRows<'a, T> {
    pub fn new(width: usize, rows: &'a [Vec<T>]) -> Result<Self, SchemaError> {
        Relation::rows(width, rows)?;
        Ok(Self {
            rows,
            width,
            dependencies: vec![],
            keys: vec![],
        })
    }
    fn validate(&self, cols: &[usize]) -> Result<(), SchemaError> {
        if let Some(&i) = cols.iter().find(|&&i| i >= self.width) {
            return Err(SchemaError::Column(i));
        }
        Ok(())
    }
    /// Check the dependency on this borrowed snapshot before accepting it.
    pub fn with_fd(mut self, from: &[usize], to: &[usize]) -> Result<Self, SchemaError> {
        self.validate(from)?;
        self.validate(to)?;
        let fd = FunctionalDependency {
            determinant: from.iter().copied().collect(),
            dependent: to.iter().copied().collect(),
        };
        let mut seen = BTreeMap::new();
        for row in self.rows {
            let value = select(row, &fd.dependent);
            if seen
                .entry(select(row, &fd.determinant))
                .or_insert_with(|| value.clone())
                != &value
            {
                return Err(SchemaError::InvalidDependency);
            }
        }
        self.dependencies.push(fd);
        Ok(self)
    }
    pub fn with_key(mut self, columns: &[usize]) -> Result<Self, SchemaError> {
        self.validate(columns)?;
        let k = columns.iter().copied().collect();
        let mut seen = BTreeSet::new();
        if !self.rows.iter().all(|r| seen.insert(select(r, &k))) {
            return Err(SchemaError::DuplicateKey);
        }
        self.keys.push(k);
        Ok(self)
    }
    pub fn dependencies(&self) -> &[FunctionalDependency] {
        &self.dependencies
    }
    pub fn closure(&self, columns: &[usize]) -> Result<Support, SchemaError> {
        self.validate(columns)?;
        let mut known: Support = columns.iter().copied().collect();
        loop {
            let before = known.len();
            for fd in &self.dependencies {
                if fd.determinant.is_subset(&known) {
                    known.extend(&fd.dependent)
                }
            }
            if self.keys.iter().any(|k| k.is_subset(&known)) {
                return Ok((0..self.width).collect());
            }
            if before == known.len() {
                return Ok(known);
            }
        }
    }
    pub fn is_unique(&self, columns: &[usize]) -> Result<bool, SchemaError> {
        let known = self.closure(columns)?;
        Ok(self.keys.iter().any(|k| k.is_subset(&known)))
    }
    /// Project raw attributes. Non-injective callbacks cannot confer uniqueness.
    pub fn project(
        &self,
        cols: &[usize],
    ) -> Result<Plan<impl Expression<Item = Vec<T>> + use<'a, T>>, SchemaError> {
        let unique = self.is_unique(cols)?;
        Ok(Plan(Keys {
            rows: self.rows,
            cols: cols.to_vec(),
            unique,
        }))
    }
    pub fn group_by(
        &self,
        cols: &[usize],
    ) -> Result<Plan<impl Expression<Item = Group<T>> + use<'a, T>>, SchemaError> {
        let unique = self.is_unique(cols)?;
        Ok(Plan(Grouped(Keys {
            rows: self.rows,
            cols: cols.to_vec(),
            unique,
        })))
    }
    /// Equijoin on ordered column lists, then project the concatenated row.
    /// Validate totality independently of the right-hand key proof.
    pub fn join_project(
        &self,
        right: &Self,
        left_cols: &[usize],
        right_cols: &[usize],
        fields: Vec<Scalar<'a, T>>,
    ) -> Result<Plan<impl Expression<Item = Vec<T>> + use<'a, T>>, SchemaError> {
        self.lookup(right, left_cols, right_cols, fields, None)
    }
    fn lookup(
        &self,
        right: &Self,
        left_cols: &[usize],
        right_cols: &[usize],
        fields: Vec<Scalar<'a, T>>,
        coverage: Option<bool>,
    ) -> Result<Plan<impl Expression<Item = Vec<T>> + use<'a, T>>, SchemaError> {
        if left_cols.len() != right_cols.len() {
            return Err(SchemaError::KeyArity);
        }
        self.validate(left_cols)?;
        let unique = right.is_unique(right_cols)?;
        let width = self
            .width
            .checked_add(right.width)
            .ok_or(SchemaError::Width)?;
        for f in &fields {
            f.validate(width)?
        }
        let local = fields
            .iter()
            .all(|f| f.dependencies().iter().all(|&i| i < self.width));
        let removable = unique
            && local
            && coverage.unwrap_or_else(|| {
                let keys: BTreeSet<_> = right.rows.iter().map(|r| key(r, right_cols)).collect();
                self.rows.iter().all(|x| keys.contains(&key(x, left_cols)))
            });
        Ok(Plan(Lookup {
            left: self.rows,
            right: right.rows,
            l: left_cols.to_vec(),
            r: right_cols.to_vec(),
            fields,
            removable,
        }))
    }
}
struct Keys<'a, T> {
    rows: &'a [Vec<T>],
    cols: Vec<usize>,
    unique: bool,
}
impl<T: Clone> Expression for Keys<'_, T> {
    type Item = Vec<T>;
    fn properties(&self) -> Properties {
        Properties {
            unique: self.unique,
            ..Properties::default()
        }
    }
    fn visit(&self, _: &mut Execution, emit: impl FnMut(Self::Item)) {
        self.rows.iter().map(|r| key(r, &self.cols)).for_each(emit)
    }
}
type Group<T> = (Vec<T>, Vec<Vec<T>>);
struct Grouped<'a, T>(Keys<'a, T>);
impl<T: Clone + Ord> Expression for Grouped<'_, T> {
    type Item = Group<T>;
    fn describe(&self, b: &mut Builder) -> usize {
        b.add(Kind::KeyGroups(self.0.unique), self.properties(), vec![])
    }
    fn properties(&self) -> Properties {
        Properties {
            ascending: true,
            unique: true,
            complete: false,
        }
    }
    fn visit(&self, run: &mut Execution, emit: impl FnMut(Self::Item)) {
        let k = |r: &Vec<T>| key(r, &self.0.cols);
        if run.action() == Some(Action::SingletonGroups) {
            let mut rows = self.0.rows.to_vec();
            rows.sort_by_cached_key(k);
            rows.into_iter().map(|r| (k(&r), vec![r])).for_each(emit)
        } else {
            crate::group_by(self.0.rows.to_vec(), k)
                .into_groups()
                .for_each(emit)
        }
    }
}
struct Lookup<'a, T> {
    left: &'a [Vec<T>],
    right: &'a [Vec<T>],
    l: Vec<usize>,
    r: Vec<usize>,
    fields: Vec<Scalar<'a, T>>,
    removable: bool,
}
impl<T: Clone + Ord> Expression for Lookup<'_, T> {
    type Item = Vec<T>;
    fn describe(&self, b: &mut Builder) -> usize {
        b.add(Kind::Lookup(self.removable), self.properties(), vec![])
    }
    fn visit(&self, run: &mut Execution, mut emit: impl FnMut(Self::Item)) {
        let skip = run.action() == Some(Action::SkipJoin);
        let project = |row: &[T]| self.fields.iter().map(|f| f.read(row)).collect();
        for x in self.left {
            if skip {
                emit(project(x));
                continue;
            }
            let k = key(x, &self.l);
            for y in self.right {
                if k == key(y, &self.r) {
                    emit(project(&[x.as_slice(), y.as_slice()].concat()))
                }
            }
        }
    }
}
