//! Attribute-scoped expressions for uniform cells. Positions refer to the
//! immediate input schema, never to a global column number.
use super::{Action, Builder, Execution, Expression, Kind, Plan};
use std::{collections::BTreeSet, rc::Rc};

mod flow;
pub use flow::analysis;
pub use flow::domain;
pub use flow::fixed;
mod functional;
pub use flow::{Flow, Inferred};
pub use functional::{Catalog, CheckedRows, Columns, Constraint, FunctionalDependency};
pub type Support = BTreeSet<usize>;
type Eval<'a, T, U> = dyn Fn(&dyn Fn(usize) -> T) -> U + 'a;

/// Only structural constructors can supply support. Callbacks see values,
/// never the row accessor. All callbacks must be pure and total.
pub struct Scalar<'a, T, U = T> {
    direct: Option<usize>,
    support: Support,
    eval: Rc<Eval<'a, T, U>>,
}
impl<T, U> Clone for Scalar<'_, T, U> {
    fn clone(&self) -> Self {
        Self {
            direct: self.direct,
            support: self.support.clone(),
            eval: self.eval.clone(),
        }
    }
}
pub fn column<'a, T: 'a>(i: usize) -> Scalar<'a, T> {
    Scalar {
        direct: Some(i),
        support: [i].into(),
        eval: Rc::new(move |get| get(i)),
    }
}
pub fn constant<'a, T: 'a, U: Clone + 'a>(u: U) -> Scalar<'a, T, U> {
    Scalar {
        direct: None,
        support: Support::new(),
        eval: Rc::new(move |_| u.clone()),
    }
}
impl<'a, T: 'a, U: 'a> Scalar<'a, T, U> {
    pub fn dependencies(&self) -> &Support {
        &self.support
    }
    pub fn map<V: 'a>(self, f: impl Fn(U) -> V + 'a) -> Scalar<'a, T, V> {
        Scalar {
            direct: None,
            support: self.support,
            eval: Rc::new(move |get| f((self.eval)(get))),
        }
    }
    pub fn zip<V: 'a>(self, r: Scalar<'a, T, V>) -> Scalar<'a, T, (U, V)> {
        Scalar {
            direct: None,
            support: self.support.union(&r.support).copied().collect(),
            eval: Rc::new(move |get| ((self.eval)(get), (r.eval)(get))),
        }
    }
    fn validate(&self, width: usize) -> Result<(), SchemaError> {
        if let Some(&i) = self.support.range(width..).next() {
            return Err(SchemaError::Column(i));
        }
        Ok(())
    }
    /// Substitute each referenced output by its defining input expression.
    pub fn compose(&self, fields: &[Scalar<'a, T>]) -> Result<Self, SchemaError> {
        self.validate(fields.len())?;
        let support = self
            .support
            .iter()
            .flat_map(|&i| fields[i].support.iter().copied())
            .collect();
        let fields = fields.to_vec();
        let eval = self.eval.clone();
        Ok(Self {
            direct: self.direct.and_then(|i| fields[i].direct),
            support,
            eval: Rc::new(move |get| eval(&|i| (fields[i].eval)(get))),
        })
    }
    fn shift(&self, n: usize) -> Self {
        let eval = self.eval.clone();
        Self {
            direct: self.direct.map(|i| i - n),
            support: self.support.iter().map(|i| i - n).collect(),
            eval: Rc::new(move |get| eval(&|i| get(i - n))),
        }
    }
    fn read(&self, row: &[T]) -> U
    where
        T: Clone,
    {
        (self.eval)(&|i| row[i].clone())
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum SchemaError {
    Width,
    InvalidDependency,
    DifferentCatalog,
    InvalidInclusion,
    InvalidRange,
    Table(usize),
    DuplicateKey,
    KeyArity,
    Column(usize),
}

type Predicate<'a, T> = Scalar<'a, T, bool>;
pub struct Relation<'a, T> {
    width: usize,
    node: Node<'a, T>,
}
enum Node<'a, T> {
    Input(&'a [Vec<T>]),
    Map(Box<Relation<'a, T>>, Vec<Scalar<'a, T>>),
    Filter(Box<Relation<'a, T>>, Vec<Placement<'a, T>>),
    Join(Box<Relation<'a, T>>, Box<Relation<'a, T>>, Predicate<'a, T>),
}
struct Placement<'a, T> {
    offset: usize,
    test: Predicate<'a, T>,
}

impl<'a, T: Clone + 'a> Relation<'a, T> {
    pub fn rows(width: usize, rows: &'a [Vec<T>]) -> Result<Self, SchemaError> {
        if rows.iter().any(|r| r.len() != width) {
            return Err(SchemaError::Width);
        }
        Ok(Self {
            width,
            node: Node::Input(rows),
        })
    }
    pub fn plan(self) -> Plan<Self> {
        Plan(self)
    }
    pub fn map(self, fields: Vec<Scalar<'a, T>>) -> Result<Self, SchemaError> {
        for f in &fields {
            f.validate(self.width)?
        }
        Ok(Self {
            width: fields.len(),
            node: Node::Map(Box::new(self), fields),
        })
    }
    /// The condition sees the concatenated left and right schemas.
    pub fn join(self, r: Self, on: Predicate<'a, T>) -> Result<Self, SchemaError> {
        let width = self.width.checked_add(r.width).ok_or(SchemaError::Width)?;
        on.validate(width)?;
        Ok(Self {
            width,
            node: Node::Join(Box::new(self), Box::new(r), on),
        })
    }
    fn size(&self) -> usize {
        1 + match &self.node {
            Node::Input(_) => 0,
            Node::Filter(x, _) | Node::Map(x, _) => x.size(),
            Node::Join(x, y, _) => x.size() + y.size(),
        }
    }
    pub fn restrict(self, mut p: Predicate<'a, T>) -> Result<Self, SchemaError> {
        p.validate(self.width)?;
        let mut at = &self;
        let mut offset = 0;
        let mut placements = vec![];
        // Relative preorder offsets distinguish occurrences, even in self-joins.
        loop {
            placements.push(Placement {
                offset,
                test: p.clone(),
            });
            offset += 1;
            match &at.node {
                Node::Input(_) => break,
                Node::Filter(x, _) => at = x,
                Node::Map(x, fields) => {
                    p = p.compose(fields)?;
                    at = x
                }
                Node::Join(x, y, _) => {
                    if p.support.iter().all(|&i| i < x.width) {
                        at = x
                    } else if p.support.iter().all(|&i| i >= x.width) {
                        offset += x.size();
                        p = p.shift(x.width);
                        at = y
                    } else {
                        break;
                    }
                }
            }
        }
        Ok(Self {
            width: self.width,
            node: Node::Filter(Box::new(self), placements),
        })
    }
    fn execute_at<'b>(
        &'b self,
        run: &mut Execution,
        next: &mut usize,
        pending: &mut Vec<(usize, &'b Predicate<'a, T>)>,
    ) -> Vec<Vec<T>> {
        let id = *next;
        *next += 1;
        let mut rows = match &self.node {
            Node::Input(xs) => xs.to_vec(),
            Node::Map(x, fs) => {
                run.action();
                x.execute_at(run, next, pending)
                    .into_iter()
                    .map(|r| fs.iter().map(|f| f.read(&r)).collect())
                    .collect()
            }
            Node::Filter(x, places) => {
                let depth = match run.action() {
                    Some(Action::PushThrough(d)) => d,
                    _ => 0,
                };
                let place = &places[depth];
                pending.push((*next + place.offset, &place.test));
                let rows = x.execute_at(run, next, pending);
                pending.pop();
                rows
            }
            Node::Join(x, y, on) => {
                run.action();
                let left = x.execute_at(run, next, pending);
                let right = y.execute_at(run, next, pending);
                let mut out = vec![];
                for a in left {
                    for b in &right {
                        let row = [a.as_slice(), b.as_slice()].concat();
                        if on.read(&row) {
                            out.push(row)
                        }
                    }
                }
                out
            }
        };
        for &(target, p) in pending.iter().rev() {
            if target == id {
                rows.retain(|row| p.read(row))
            }
        }
        rows
    }
}
impl<T: Clone> Expression for Relation<'_, T> {
    type Item = Vec<T>;
    fn describe(&self, b: &mut Builder) -> usize {
        let (kind, children) = match &self.node {
            Node::Input(_) => (Kind::Source, vec![]),
            Node::Map(x, _) => (Kind::AttributeMap, vec![x.describe(b)]),
            Node::Filter(x, p) => (Kind::AttributeFilter(p.len() - 1), vec![x.describe(b)]),
            Node::Join(x, y, _) => (Kind::AttributeJoin, vec![x.describe(b), y.describe(b)]),
        };
        b.add(kind, self.properties(), children)
    }
    fn visit(&self, run: &mut Execution, emit: impl FnMut(Vec<T>)) {
        self.execute_at(run, &mut 0, &mut vec![])
            .into_iter()
            .for_each(emit)
    }
}
