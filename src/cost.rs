use persist_collections_proof_kernel::ceil_div;
use std::cmp::Ordering;

/// Input variables shared by every physical strategy cost formula.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CostVariable {
    DataBytes,
    ChangeBytes,
    PageBytes,
    EntryCount,
    CollectionCount,
    Fanout,
}

/// One workload point at which strategy formulae can be compared.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct WorkloadScale {
    pub data_bytes: u64,
    pub change_bytes: u64,
    pub page_bytes: u64,
    pub entry_count: u64,
    pub collection_count: u64,
    pub fanout: u64,
}

impl WorkloadScale {
    const fn variable(self, variable: CostVariable) -> u64 {
        match variable {
            CostVariable::DataBytes => self.data_bytes,
            CostVariable::ChangeBytes => self.change_bytes,
            CostVariable::PageBytes => self.page_bytes,
            CostVariable::EntryCount => self.entry_count,
            CostVariable::CollectionCount => self.collection_count,
            CostVariable::Fanout => self.fanout,
        }
    }
}

/// A representation-independent integer expression for one resource cost.
///
/// Arithmetic saturates at `u64::MAX`, so an estimate never wraps into a
/// deceptively small value. Division rounds upward. `CeilLog` is zero at zero
/// or one and rejects bases below two.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CostFormula {
    Constant(u64),
    Variable(CostVariable),
    Add(Box<Self>, Box<Self>),
    Multiply(Box<Self>, Box<Self>),
    CeilDiv(Box<Self>, Box<Self>),
    CeilLog { base: Box<Self>, value: Box<Self> },
    Maximum(Box<Self>, Box<Self>),
}

impl CostFormula {
    pub const fn constant(value: u64) -> Self {
        Self::Constant(value)
    }

    pub const fn variable(variable: CostVariable) -> Self {
        Self::Variable(variable)
    }

    pub fn plus(self, other: Self) -> Self {
        Self::Add(Box::new(self), Box::new(other))
    }

    pub fn times(self, other: Self) -> Self {
        Self::Multiply(Box::new(self), Box::new(other))
    }

    pub fn ceil_div(self, denominator: Self) -> Self {
        Self::CeilDiv(Box::new(self), Box::new(denominator))
    }

    pub fn ceil_log(self, value: Self) -> Self {
        Self::CeilLog {
            base: Box::new(self),
            value: Box::new(value),
        }
    }

    pub fn maximum(self, other: Self) -> Self {
        Self::Maximum(Box::new(self), Box::new(other))
    }

    pub fn evaluate(&self, scale: WorkloadScale) -> Result<u64, CostModelError> {
        match self {
            Self::Constant(value) => Ok(*value),
            Self::Variable(variable) => Ok(scale.variable(*variable)),
            Self::Add(left, right) => {
                Ok(left.evaluate(scale)?.saturating_add(right.evaluate(scale)?))
            }
            Self::Multiply(left, right) => {
                Ok(left.evaluate(scale)?.saturating_mul(right.evaluate(scale)?))
            }
            Self::CeilDiv(numerator, denominator) => {
                let numerator = numerator.evaluate(scale)?;
                let denominator = denominator.evaluate(scale)?;
                if denominator == 0 {
                    return Err(CostModelError::DivisionByZero);
                }
                ceil_div(numerator, denominator).ok_or(CostModelError::DivisionByZero)
            }
            Self::CeilLog { base, value } => {
                ceil_log(base.evaluate(scale)?, value.evaluate(scale)?)
            }
            Self::Maximum(left, right) => Ok(left.evaluate(scale)?.max(right.evaluate(scale)?)),
        }
    }
}

fn ceil_log(base: u64, value: u64) -> Result<u64, CostModelError> {
    if base < 2 {
        return Err(CostModelError::InvalidLogBase);
    }
    if value <= 1 {
        return Ok(0);
    }
    let mut exponent = 0_u64;
    let mut power = 1_u64;
    while power < value {
        exponent = exponent.saturating_add(1);
        let next = power.saturating_mul(base);
        if next == power {
            return Ok(exponent);
        }
        power = next;
    }
    Ok(exponent)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CostModelError {
    DivisionByZero,
    InvalidLogBase,
}

/// Comparable resource costs. `work_units` is strategy-defined abstract work;
/// elapsed wall-clock time belongs to [`CostSample`].
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct CostVector {
    pub read_bytes: u64,
    pub written_bytes: u64,
    pub work_units: u64,
    pub peak_memory_bytes: u64,
    pub sync_operations: u64,
    pub allocated_bytes: u64,
}

impl CostVector {
    pub fn saturating_add(self, other: Self) -> Self {
        Self {
            read_bytes: self.read_bytes.saturating_add(other.read_bytes),
            written_bytes: self.written_bytes.saturating_add(other.written_bytes),
            work_units: self.work_units.saturating_add(other.work_units),
            peak_memory_bytes: self.peak_memory_bytes.max(other.peak_memory_bytes),
            sync_operations: self.sync_operations.saturating_add(other.sync_operations),
            allocated_bytes: self.allocated_bytes.saturating_add(other.allocated_bytes),
        }
    }

    /// Compare every resource without imposing arbitrary weights.
    pub fn pareto_compare(self, other: Self) -> ParetoComparison {
        let dimensions = [
            self.read_bytes.cmp(&other.read_bytes),
            self.written_bytes.cmp(&other.written_bytes),
            self.work_units.cmp(&other.work_units),
            self.peak_memory_bytes.cmp(&other.peak_memory_bytes),
            self.sync_operations.cmp(&other.sync_operations),
            self.allocated_bytes.cmp(&other.allocated_bytes),
        ];
        let lower = dimensions.contains(&Ordering::Less);
        let higher = dimensions.contains(&Ordering::Greater);
        match (lower, higher) {
            (false, false) => ParetoComparison::Equivalent,
            (true, false) => ParetoComparison::Better,
            (false, true) => ParetoComparison::Worse,
            (true, true) => ParetoComparison::Incomparable,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ParetoComparison {
    Better,
    Equivalent,
    Worse,
    Incomparable,
}

/// Formulae supplied by one freely selectable physical strategy.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StrategyCostModel {
    pub read_bytes: CostFormula,
    pub written_bytes: CostFormula,
    pub work_units: CostFormula,
    pub peak_memory_bytes: CostFormula,
    pub sync_operations: CostFormula,
    pub allocated_bytes: CostFormula,
}

impl StrategyCostModel {
    pub fn evaluate(&self, scale: WorkloadScale) -> Result<CostVector, CostModelError> {
        Ok(CostVector {
            read_bytes: self.read_bytes.evaluate(scale)?,
            written_bytes: self.written_bytes.evaluate(scale)?,
            work_units: self.work_units.evaluate(scale)?,
            peak_memory_bytes: self.peak_memory_bytes.evaluate(scale)?,
            sync_operations: self.sync_operations.evaluate(scale)?,
            allocated_bytes: self.allocated_bytes.evaluate(scale)?,
        })
    }
}

/// A measured operation paired with its logical change size.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CostSample {
    pub logical_change_bytes: u64,
    pub elapsed_nanoseconds: u64,
    pub resources: CostVector,
}

impl CostSample {
    /// Return the exact write-amplification fraction. A zero-sized logical
    /// change has no defined amplification and returns `None`.
    pub const fn write_amplification(self) -> Option<CostRatio> {
        if self.logical_change_bytes == 0 {
            None
        } else {
            Some(CostRatio {
                numerator: self.resources.written_bytes,
                denominator: self.logical_change_bytes,
            })
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CostRatio {
    pub numerator: u64,
    pub denominator: u64,
}

/// Conventional whole-value serialization model: a small logical change still
/// reads, rewrites, works over, and temporarily holds the whole value.
pub fn full_serialization_cost_model() -> StrategyCostModel {
    let data = CostFormula::variable(CostVariable::DataBytes);
    StrategyCostModel {
        read_bytes: data.clone(),
        written_bytes: data.clone(),
        work_units: data.clone(),
        peak_memory_bytes: data.clone(),
        sync_operations: CostFormula::constant(2),
        allocated_bytes: data,
    }
}

/// Illustrative path-copying model. It is a comparison formula, not a required
/// storage implementation: callers may supply any other model.
pub fn cow_bplus_tree_cost_model() -> StrategyCostModel {
    let data = CostFormula::variable(CostVariable::DataBytes);
    let change = CostFormula::variable(CostVariable::ChangeBytes);
    let page = CostFormula::variable(CostVariable::PageBytes);
    let fanout = CostFormula::variable(CostVariable::Fanout);
    let collections = CostFormula::variable(CostVariable::CollectionCount);
    let data_pages = data
        .ceil_div(page.clone())
        .maximum(CostFormula::constant(1));
    let collection_height = fanout.clone().ceil_log(data_pages);
    let catalog_height = fanout.ceil_log(collections.maximum(CostFormula::constant(1)));
    let touched_pages = collection_height
        .plus(catalog_height)
        .plus(CostFormula::constant(2));
    let path_bytes = page.times(touched_pages);
    let changed_path = change.plus(path_bytes);
    StrategyCostModel {
        read_bytes: changed_path.clone(),
        written_bytes: changed_path.clone(),
        work_units: changed_path.clone(),
        peak_memory_bytes: changed_path.clone(),
        sync_operations: CostFormula::constant(2),
        allocated_bytes: changed_path,
    }
}

/// Resource totals plus a critical-path estimate. Latency units are
/// comparable within a decision, not elapsed nanoseconds.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CostEstimate {
    pub resources: CostVector,
    pub latency_units: u64,
}
impl CostEstimate {
    pub(crate) fn memory(work_units: u64, slots: u64, latency_units: u64) -> Self {
        Self {
            resources: CostVector {
                work_units,
                peak_memory_bytes: slots.saturating_mul(8),
                ..Default::default()
            },
            latency_units,
        }
    }
}

/// Integer conversion factors into a common penalty unit. All zeros tie.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Weights {
    pub cpu: u64,
    pub memory: u64,
    pub disk_io: u64,
    pub latency: u64,
    pub sync: u64,
}

/// Choose the resource to minimize independently of candidate eligibility.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Objective {
    #[default]
    Cpu,
    Memory,
    DiskIo,
    Latency,
    Weighted(Weights),
}
impl Objective {
    pub fn score(self, estimate: CostEstimate) -> u64 {
        let c = estimate.resources;
        let io = c.read_bytes.saturating_add(c.written_bytes);
        match self {
            Self::Cpu => c.work_units,
            Self::Memory => c.peak_memory_bytes,
            Self::DiskIo => io,
            Self::Latency => estimate.latency_units,
            Self::Weighted(w) => [
                (w.cpu, c.work_units),
                (w.memory, c.peak_memory_bytes),
                (w.disk_io, io),
                (w.latency, estimate.latency_units),
                (w.sync, c.sync_operations),
            ]
            .into_iter()
            .fold(0u64, |sum, (weight, value)| {
                sum.saturating_add(weight.saturating_mul(value))
            }),
        }
    }
}

/// Inclusive upper bounds on estimates, in the units used by Objective.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Constraints {
    pub cpu: Option<u64>,
    pub memory_bytes: Option<u64>,
    pub disk_bytes: Option<u64>,
    pub latency: Option<u64>,
    pub sync: Option<u64>,
}

impl CostEstimate {
    fn dimensions(self) -> [u64; 5] {
        [
            self.resources.work_units,
            self.resources.peak_memory_bytes,
            Objective::DiskIo.score(self),
            self.latency_units,
            self.resources.sync_operations,
        ]
    }
    /// No worse on every axis and strictly better on at least one.
    pub fn dominates(self, other: Self) -> bool {
        let a = self.dimensions();
        let b = other.dimensions();
        a != b && a.into_iter().zip(b).all(|(x, y)| x <= y)
    }
}

impl Constraints {
    pub fn allows(self, c: CostEstimate) -> bool {
        use crate::rewrite::{Order, PredicateCost, conjunction};
        // Checking a scalar bound costs one comparison. Checking combined
        // I/O also needs a saturating addition. Assume equal rejection rates
        // for enabled bounds when no distribution is available.
        let disk = PredicateCost {
            work: 2,
            rejects: u32::from(self.disk_bytes.is_some()),
        };
        let latency = PredicateCost {
            work: 1,
            rejects: u32::from(self.latency.is_some()),
        };
        let tail = conjunction(
            |x: &CostEstimate| {
                self.disk_bytes
                    .is_none_or(|m| Objective::DiskIo.score(*x) <= m)
            },
            |x: &CostEstimate| self.latency.is_none_or(|m| x.latency_units <= m),
            Order::Independent(disk, latency),
        );
        self.cpu.is_none_or(|m| c.resources.work_units <= m)
            && self
                .memory_bytes
                .is_none_or(|m| c.resources.peak_memory_bytes <= m)
            && tail(&c)
            && self.sync.is_none_or(|m| c.resources.sync_operations <= m)
    }
    pub(crate) fn candidates<P: Copy>(
        self,
        paths: &[(P, CostEstimate)],
    ) -> impl Iterator<Item = (P, CostEstimate)> {
        crate::map(
            crate::pareto(paths, move |x| self.allows(x.1), |a, b| a.1.dominates(b.1)),
            |(_, x)| *x,
        )
    }
    /// Stable Pareto frontier. Supply one estimate per eligible path.
    /// Equal cost vectors survive together. Empty means infeasible.
    pub fn frontier<P: Copy>(self, paths: &[(P, CostEstimate)]) -> Vec<(P, CostEstimate)> {
        self.candidates(paths).collect()
    }
}

/// In-memory adapters always have an eligible zero-extra-slot path.
/// Use Controller::step_constrained for arbitrary, possibly infeasible bounds.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum PlanningMode {
    #[default]
    Scalar,
    Pareto {
        memory_bytes: Option<u64>,
    },
}
impl PlanningMode {
    pub(crate) fn filter<P: Copy, const N: usize>(
        self,
        paths: [(P, Option<CostEstimate>); N],
    ) -> [(P, Option<CostEstimate>); N] {
        let Self::Pareto { memory_bytes } = self else {
            return paths;
        };
        let limits = Constraints {
            memory_bytes,
            ..Default::default()
        };
        let kept = crate::pareto(
            &paths,
            |x| x.1.is_some_and(|c| limits.allows(c)),
            |x, y| x.1.zip(y.1).is_some_and(|(a, b)| a.dominates(b)),
        );
        let mut result = paths.map(|(p, _)| (p, None));
        for (i, item) in kept {
            result[i] = *item;
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scale() -> WorkloadScale {
        WorkloadScale {
            data_bytes: 1_073_741_824,
            change_bytes: 1_024,
            page_bytes: 16_384,
            entry_count: 1_000_000,
            collection_count: 100,
            fanout: 16,
        }
    }

    #[test]
    fn formulae_compare_strategies_at_the_same_workload_point() {
        let full = full_serialization_cost_model().evaluate(scale()).unwrap();
        let cow = cow_bplus_tree_cost_model().evaluate(scale()).unwrap();
        assert_eq!(full.written_bytes, 1_073_741_824);
        assert_eq!(cow.written_bytes, 132_096);
        assert_eq!(cow.pareto_compare(full), ParetoComparison::Better);
    }

    #[test]
    fn formula_errors_and_overflow_cannot_look_like_cheap_strategies() {
        let invalid = CostFormula::constant(1).ceil_div(CostFormula::constant(0));
        assert_eq!(
            invalid.evaluate(scale()),
            Err(CostModelError::DivisionByZero)
        );
        let saturated = CostFormula::constant(u64::MAX).plus(CostFormula::constant(1));
        assert_eq!(saturated.evaluate(scale()), Ok(u64::MAX));
    }

    #[test]
    fn measurements_keep_write_amplification_exact() {
        let sample = CostSample {
            logical_change_bytes: 1_024,
            elapsed_nanoseconds: 50_000,
            resources: CostVector {
                written_bytes: 65_536,
                ..CostVector::default()
            },
        };
        assert_eq!(
            sample.write_amplification(),
            Some(CostRatio {
                numerator: 65_536,
                denominator: 1_024
            })
        );
    }

    #[test]
    fn pareto_comparison_does_not_hide_tradeoffs_in_one_score() {
        let low_writes = CostVector {
            written_bytes: 10,
            sync_operations: 3,
            ..CostVector::default()
        };
        let low_syncs = CostVector {
            written_bytes: 20,
            sync_operations: 1,
            ..CostVector::default()
        };
        assert_eq!(
            low_writes.pareto_compare(low_syncs),
            ParetoComparison::Incomparable
        );
    }
}
