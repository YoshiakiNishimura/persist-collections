//! Independent limits for encoded records and retained decoded page data.
mod calibration;
mod prior;
pub use prior::BranchForecast;
mod ranges;
use super::{CachePolicy, Page, PageEviction, Pool, ReadSession};
use crate::{
    Constraints, CostEstimate, Objective,
    adaptive::{Controller, SelectionError},
};
pub use calibration::Calibration;
use persist_collections_proof_kernel::cache_release;
pub use ranges::{
    AdaptiveRanges, Evaluation, MeasuredCost, MeasuredCosts, RangeCosts, RangeDecision,
    RangeStrategy, Retention,
};
use std::{collections::VecDeque, convert::Infallible};

/// Bytes occupied by page records, including their length fields.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EncodedBytes(pub usize);
/// Bytes retained by decoded page payloads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ResidentBytes(pub usize);
/// Hard limit on charged decoded payloads, independent of the encoded limit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MemoryBudget(pub usize);

/// Observations for one pinned session.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Usage {
    /// Same count as CacheStats.bytes.
    pub encoded: EncodedBytes,
    /// Absent for legacy sessions without heap accounting.
    pub resident: Option<ResidentBytes>,
    /// Maximum retained payload charge, if configured.
    pub budget: Option<MemoryBudget>,
}

/// Report stable, additional heap bytes per key and value, excluding inline
/// storage. Charge shared data per reference for a conservative bound.
/// Return None for unknown sizes. Such pages bypass admission.
pub struct Sizing<K, V> {
    /// Additional bytes for each separator or leaf key.
    pub key: fn(&K) -> Option<usize>,
    /// Additional bytes for each leaf value.
    pub value: fn(&V) -> Option<usize>,
}

/// Optimizer candidate. The session's memory budget survives plan changes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Plan {
    /// Encoded bytes, page count and eligible page types.
    pub policy: CachePolicy,
    /// Which pages to release first.
    pub eviction: PageEviction,
}

#[derive(Default)]
struct Charges {
    queue: VecDeque<usize>,
    bytes: usize,
}

pub(super) struct Meter<K, V> {
    budget: MemoryBudget,
    sizing: Sizing<K, V>,
    ordinary: Charges,
    protected: Charges,
    controller: Controller<Plan>,
}

fn vector_bytes<T>(items: &Vec<T>) -> Option<usize> {
    items.capacity().checked_mul(size_of::<T>())
}

impl<K, V> Meter<K, V> {
    fn total(&self) -> usize {
        self.ordinary.bytes + self.protected.bytes
    }
    pub(super) fn fits(&self, size: usize) -> bool {
        size <= self.budget.0 - self.total()
    }
    pub(super) fn measure(&self, page: &Page<K, V>, branch: bool) -> Option<usize> {
        let size = self.sizing.bytes(page)?;
        let reserved = if branch { 0 } else { self.protected.bytes };
        (size <= self.budget.0 - reserved).then_some(size)
    }
    fn charges(&mut self, protected: bool) -> &mut Charges {
        if protected {
            &mut self.protected
        } else {
            &mut self.ordinary
        }
    }
    pub(super) fn reserve(&mut self, size: usize, protected: bool) {
        let q = self.charges(protected);
        q.queue.push_back(size);
        q.bytes += size;
        debug_assert!(self.total() <= self.budget.0);
    }
    pub(super) fn release(&mut self, protected: bool) {
        let q = self.charges(protected);
        // Each page admission appends exactly one charge to the same queue.
        q.bytes -= q.queue.pop_front().expect("resident page charge");
    }
}

impl<K, V, F> ReadSession<K, V, F> {
    /// Observe encoded occupancy separately from decoded payload storage.
    pub fn cache_usage(&self) -> Usage {
        let meter = self.pool.meter.as_deref();
        Usage {
            encoded: EncodedBytes(self.pool.stats.bytes),
            resident: meter.map(|m| ResidentBytes(m.total())),
            budget: meter.map(|m| m.budget),
        }
    }

    /// Replace the cache without changing the pinned version. Start empty,
    /// retaining cumulative probe statistics. Charges include the page object,
    /// allocated vector capacity and reported nested allocations. Cache tables,
    /// allocator overhead, transient reads and OS caches are outside this budget.
    pub fn configure_cache(&mut self, plan: Plan, budget: MemoryBudget, sizing: Sizing<K, V>) {
        self.install_cache(Controller::new(plan), budget, sizing);
    }

    fn install_cache(
        &mut self,
        controller: Controller<Plan>,
        budget: MemoryBudget,
        sizing: Sizing<K, V>,
    ) {
        let Plan { policy, eviction } = controller.active();
        let mut stats = self.pool.stats;
        stats.bytes = 0;
        stats.pages = 0;
        self.pool = Pool {
            policy,
            root_address: self.pool.root_address,
            root_entry: None,
            tags: Vec::new(),
            direct: Vec::new(),
            entries: Default::default(),
            fifo: VecDeque::new(),
            protected: (eviction == PageEviction::BranchPriority
                && matches!(policy, CachePolicy::All { .. }))
            .then(Box::default),
            stats,
            scan: self.pool.scan,
            shared: false,
            meter: Some(Box::new(Meter {
                controller,
                budget,
                sizing,
                ordinary: Charges::default(),
                protected: Charges::default(),
            })),
        };
    }

    /// Apply the common constrained optimizer to caller estimates. A switch
    /// discards resident pages. Admission still enforces the actual charge.
    ///
    /// # Errors
    /// Returns Infeasible before configuration or without a feasible path,
    /// and DuplicatePath for repeated candidates. Errors preserve the cache.
    pub fn adapt_cache(
        &mut self,
        objective: Objective,
        paths: &[(Plan, CostEstimate)],
    ) -> Result<Plan, SelectionError<Infallible>> {
        let meter = self.pool.meter.as_mut().ok_or(SelectionError::Infeasible)?;
        let mut next = meter.controller.clone();
        next.set_objective(objective);
        let limits = Constraints {
            memory_bytes: Some(u64::try_from(meter.budget.0).unwrap_or(u64::MAX)),
            ..Constraints::default()
        };
        next.step_constrained(limits, paths, |_| Ok(()))?;
        let plan = next.active();
        if plan == meter.controller.active() {
            meter.controller = next;
        } else {
            let budget = meter.budget;
            let sizing = Sizing {
                key: meter.sizing.key,
                value: meter.sizing.value,
            };
            self.install_cache(next, budget, sizing);
        }
        Ok(plan)
    }

    // As adapt_cache, but a changed plan keeps resident pages: the pool only
    // widens to what the chosen path admits. The controller holds a first
    // proposal to damp the cost of refilling. Where the caller says there is
    // none to damp, the same candidates are put again, which confirms it.
    pub(super) fn adapt_retained(
        &mut self,
        objective: Objective,
        paths: &[(Plan, CostEstimate)],
        confirm: impl FnOnce(Plan) -> bool,
    ) -> Result<Plan, SelectionError<Infallible>> {
        let meter = self.pool.meter.as_mut().ok_or(SelectionError::Infeasible)?;
        let mut next = meter.controller.clone();
        next.set_objective(objective);
        let limits = Constraints {
            memory_bytes: Some(u64::try_from(meter.budget.0).unwrap_or(u64::MAX)),
            ..Constraints::default()
        };
        next.step_constrained(limits, paths, |_| Ok(()))?;
        if next.pending().is_some_and(confirm) {
            next.step_constrained(limits, paths, |_| Ok(()))?;
        }
        let plan = next.active();
        meter.controller = next;
        self.pool.widen(plan.policy);
        Ok(plan)
    }

    // Give back what the given policy does not admit. Branches survive a
    // narrowing from all pages. Anything else starts an empty pool.
    pub(super) fn narrow_cache(&mut self, policy: CachePolicy) {
        if self.pool.keep_branches(policy) {
            return;
        }
        if let Some(meter) = self.pool.meter.as_ref() {
            let (controller, budget) = (meter.controller.clone(), meter.budget);
            let sizing = Sizing {
                key: meter.sizing.key,
                value: meter.sizing.value,
            };
            let shared = self.pool.shared;
            self.install_cache(controller, budget, sizing);
            self.pool.policy = policy;
            self.pool.protected = None;
            self.pool.shared = shared;
        }
    }
}

fn level(policy: CachePolicy) -> u8 {
    match policy {
        CachePolicy::Disabled => 0,
        CachePolicy::Branches { .. } => 1,
        CachePolicy::All { .. } => 2,
    }
}

impl<K, V> Pool<K, V> {
    // Admit more kinds of page without releasing any. A pool that already
    // admits as much is left alone. Metered pools hold no direct slots.
    fn widen(&mut self, policy: CachePolicy) {
        self.shared = true;
        if level(policy) <= level(self.policy) {
            return;
        }
        if matches!(policy, CachePolicy::All { .. }) {
            // Under Branches every resident page is a branch, in one queue.
            // Under All with branch priority they form the protected queue.
            self.protected = Some(Box::new(super::BranchQueue {
                addresses: std::mem::take(&mut self.fifo),
                bytes: self.stats.bytes,
            }));
            if let Some(m) = &mut self.meter {
                debug_assert!(m.protected.queue.is_empty());
                std::mem::swap(&mut m.ordinary, &mut m.protected);
            }
        }
        self.policy = policy;
    }

    // From all pages with branch priority to branches only: release every
    // leaf and return the branches to the single queue. False if the pool
    // is not in that layout, when the caller starts an empty pool instead.
    fn keep_branches(&mut self, policy: CachePolicy) -> bool {
        if !matches!(policy, CachePolicy::Branches { .. })
            || !matches!(self.policy, CachePolicy::All { .. })
            || !self.direct.is_empty()
        {
            return false;
        }
        let Some(queue) = self.protected.take() else {
            return false;
        };
        // With a protected queue the ordinary one holds leaves only.
        while let Some(address) = self.fifo.pop_front() {
            let (_, size) = if address == self.root_address {
                self.root_entry.take()
            } else {
                self.entries.remove(&address)
            }
            .expect("resident page");
            if let Some(m) = &mut self.meter {
                m.release(false);
            }
            self.stats.pages -= 1;
            self.stats.bytes = cache_release(self.stats.bytes, size);
        }
        self.fifo = queue.addresses;
        if let Some(m) = &mut self.meter {
            std::mem::swap(&mut m.ordinary, &mut m.protected);
        }
        self.policy = policy;
        true
    }
}

impl<K, V> Sizing<K, V> {
    fn bytes(&self, page: &Page<K, V>) -> Option<usize> {
        let heap = match page {
            Page::Leaf(rows) => rows.iter().try_fold(vector_bytes(rows)?, |n, (k, v)| {
                n.checked_add((self.key)(k)?)?.checked_add((self.value)(v)?)
            }),
            Page::Branch(links) => links.iter().try_fold(vector_bytes(links)?, |n, link| {
                n.checked_add((self.key)(&link.first)?)
            }),
        }?;
        size_of::<Page<K, V>>().checked_add(heap)
    }
}
