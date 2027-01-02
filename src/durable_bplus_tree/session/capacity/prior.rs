//! Uniform independent references within each level, FIFO eviction.
use super::calibration::WHOLE;
use std::num::{NonZeroU32, NonZeroUsize};

/// Branch hit fractions in parts per million, including the reserved root.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BranchForecast {
    /// Effective page capacity after all three limits.
    pub pages: usize,
    /// Expected fraction across a first horizon starting empty.
    pub starting_ppm: u64,
    /// Characteristic-time estimate after warmup.
    pub steady_ppm: u64,
}

impl BranchForecast {
    /// Widths count reachable branch pages per level below the root.
    /// An empty slice models a single branch above leaves.
    pub fn fifo(pages: usize, widths: &[NonZeroU32], horizon: NonZeroUsize) -> Self {
        if pages == 0 {
            return Self {
                pages,
                starting_ppm: 0,
                steady_ppm: 0,
            };
        }
        let unit = u128::from(WHOLE);
        // Extra fractional digits keep occupancy accurate even for wide levels.
        let precision = unit * unit;
        let capacity = (pages - 1) as u128;
        let width = |w: &NonZeroU32| u128::from(w.get());
        let total = widths.iter().map(width).fold(0u128, u128::saturating_add);
        let mut low = 0;
        // At tau = max(width) * capacity each level holds at least
        // capacity/(capacity+1) of its pages, enough for a partial fit.
        // Larger multipliers change the mean by less than one ppm.
        let mut high = widths.iter().map(width).max().unwrap_or(1) * unit * capacity.min(unit);
        let held = |w: u128, t: u128| precision * t / (w * unit + t);
        if capacity < total && capacity != 0 {
            while high - low > 1 {
                let mid = low + (high - low) / 2;
                let occupied = widths
                    .iter()
                    .map(width)
                    .map(|w| w * held(w, mid))
                    .fold(0u128, u128::saturating_add);
                if occupied < capacity * precision {
                    low = mid;
                } else {
                    high = mid;
                }
            }
        }
        let n = horizon.get() as u128;
        let mut steady = unit;
        let mut starting = (n - 1) * unit;
        for w in widths.iter().map(width) {
            let rate = if capacity >= total {
                unit
            } else {
                held(w, low) / unit
            };
            steady += rate;
            // At scan j at most j previous pages of this level can be warm.
            // Sum min(j/w, rate) without iterating over a user-sized horizon.
            let ramp = (rate * w).div_ceil(unit).min(n);
            starting = starting
                .saturating_add(ramp * ramp.saturating_sub(1) * unit / (2 * w) + (n - ramp) * rate);
        }
        let levels = widths.len() as u128 + 1;
        let ppm = |x| u64::try_from(x / levels).unwrap_or(WHOLE).min(WHOLE);
        Self {
            pages,
            starting_ppm: ppm(starting / n),
            steady_ppm: ppm(steady),
        }
    }
}
