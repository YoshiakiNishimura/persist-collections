//! Scheduling closed intervals on one pinned tree.
use super::{DeserializeOwned, ReadSession, ScanBuffers, SnapshotFormat, io};

/// Schedule closed intervals. Each input position is a distinct destination.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum RangeBatch {
    /// Scan separately in caller order.
    Given,
    /// Scan separately in ascending lower-bound order.
    Ascending,
    /// Combine overlapping intervals and scan disjoint intervals in key order.
    #[default]
    Auto,
}

impl<K, V, F> ReadSession<K, V, F>
where
    K: Clone + Ord + DeserializeOwned,
    V: Clone + DeserializeOwned,
    F: SnapshotFormat,
{
    /// Visit each matching (original interval index, key, value) once.
    /// Keys ascend within each interval. Inverted intervals are empty.
    /// Only Given guarantees caller order across intervals. Scheduling
    /// space is proportional to the number of intervals.
    ///
    /// # Errors
    /// Stops on a scan or callback error. Earlier callback effects remain visible.
    pub fn try_visit_ranges(
        &mut self,
        ranges: &[(K, K)],
        strategy: RangeBatch,
        emit: impl FnMut(usize, &K, &V) -> io::Result<()>,
    ) -> io::Result<()> {
        self.try_visit_ranges_by(ranges, strategy, |_, _| false, emit)
    }

    /// Like [Self::try_visit_ranges]. For Auto, the caller may bridge a gap
    /// between a run's upper bound and the next lower bound, e.g. with
    /// `|hi: &u64, lo| hi.checked_add(1) == Some(*lo)`. A generous estimate
    /// can read extra rows but never delivers them outside the original ranges.
    ///
    /// # Errors
    /// A callback or read error (including in a bridged gap) stops delivery.
    pub fn try_visit_ranges_by(
        &mut self,
        ranges: &[(K, K)],
        strategy: RangeBatch,
        bridge: impl FnMut(&K, &K) -> bool,
        emit: impl FnMut(usize, &K, &V) -> io::Result<()>,
    ) -> io::Result<()> {
        self.scan_batch::<false>(ranges, strategy, None, bridge, emit)
    }

    /// Like [Self::try_visit_ranges], reusing scratch buffers across scans.
    /// With [super::CachePolicy::Branches], each run can reuse branch pages
    /// during descent to its first leaf. Other policies only reuse buffers.
    ///
    /// # Errors
    /// Stops at the first read or callback error. Prior deliveries remain visible.
    pub fn try_visit_ranges_cached<const PREFETCH: bool>(
        &mut self,
        ranges: &[(K, K)],
        strategy: RangeBatch,
        buffers: &mut ScanBuffers<PREFETCH>,
        emit: impl FnMut(usize, &K, &V) -> io::Result<()>,
    ) -> io::Result<()> {
        self.try_visit_ranges_cached_by(ranges, strategy, buffers, |_, _| false, emit)
    }

    /// Combine the gap predicate of [Self::try_visit_ranges_by] with the
    /// physical read strategy of [Self::try_visit_range_cached].
    ///
    /// # Errors
    /// A read or callback error stops delivery, including in a bridged gap.
    pub fn try_visit_ranges_cached_by<const PREFETCH: bool>(
        &mut self,
        ranges: &[(K, K)],
        strategy: RangeBatch,
        buffers: &mut ScanBuffers<PREFETCH>,
        bridge: impl FnMut(&K, &K) -> bool,
        emit: impl FnMut(usize, &K, &V) -> io::Result<()>,
    ) -> io::Result<()> {
        self.scan_batch(ranges, strategy, Some(buffers), bridge, emit)
    }

    fn scan_run<const PREFETCH: bool>(
        &mut self,
        lo: &K,
        hi: &K,
        buffers: Option<&mut ScanBuffers<PREFETCH>>,
        emit: impl FnMut(K, V) -> io::Result<()>,
    ) -> io::Result<()> {
        match buffers {
            Some(scratch) => self.try_visit_range_cached(lo, hi, scratch, emit),
            None => self.try_visit_range(lo, hi, emit),
        }
    }

    fn scan_batch<const PREFETCH: bool>(
        &mut self,
        ranges: &[(K, K)],
        strategy: RangeBatch,
        mut buffers: Option<&mut ScanBuffers<PREFETCH>>,
        mut bridge: impl FnMut(&K, &K) -> bool,
        mut emit: impl FnMut(usize, &K, &V) -> io::Result<()>,
    ) -> io::Result<()> {
        let mut order: Vec<_> = ranges
            .iter()
            .enumerate()
            .filter(|(_, (lo, hi))| lo <= hi)
            .collect();
        if strategy != RangeBatch::Given {
            order.sort_unstable_by_key(|(index, (lo, _))| (lo, *index));
        }
        let mut remaining = order.as_slice();
        let mut active = Vec::new();
        while let Some((&(index, (lo, end)), tail)) = remaining.split_first() {
            let mut hi = end;
            let mut count = 1;
            if strategy == RangeBatch::Auto {
                for (_, (next, last)) in tail {
                    if next > hi && !bridge(hi, next) {
                        break;
                    }
                    hi = hi.max(last);
                    count += 1;
                }
            }
            let (run, rest) = remaining.split_at(count);
            remaining = rest;
            if count == 1 {
                self.scan_run(lo, hi, buffers.as_deref_mut(), |key, value| {
                    emit(index, &key, &value)
                })?;
                continue;
            }
            active.clear();
            let mut pending = run.iter().peekable();
            self.scan_run(lo, hi, buffers.as_deref_mut(), |key, value| {
                while let Some(&(slot, (_, last))) =
                    pending.next_if(|(_, (start, _))| start <= &key)
                {
                    active.push((slot, last));
                }
                active.retain(|(_, last)| *last >= &key);
                for &(slot, _) in &active {
                    emit(slot, &key, &value)?;
                }
                Ok(())
            })?;
        }
        Ok(())
    }
}
