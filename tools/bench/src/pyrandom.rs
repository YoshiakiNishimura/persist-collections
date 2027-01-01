//! The generator behind the archived workloads.
//!
//! Every recorded trace was drawn from CPython's `random.Random(seed)`. A
//! measurement is comparable with the archive only if it replays the same
//! keys, so this module reproduces that generator bit for bit: MT19937 with
//! CPython's integer seeding, and the derived methods the experiments use.
//! `tests` pins the output against values taken from CPython 3.14.

use crate::cast;
const N: usize = 624;
const M: usize = 397;

#[derive(Clone)]
pub struct PyRandom {
    state: [u32; N],
    index: usize,
}

impl PyRandom {
    /// `random.Random(seed)` for a non-negative integer seed.
    pub fn new(seed: u64) -> Self {
        // CPython seeds from the 32-bit digits of the integer, least significant first.
        let key: &[u32] = &[cast::low_u32(seed), (seed >> 32) as u32];
        let key = if seed >> 32 == 0 { &key[..1] } else { key };
        let mut state = [0u32; N];
        state[0] = 19_650_218;
        for i in 1..N {
            let prev = state[i - 1];
            state[i] = 1_812_433_253u32
                .wrapping_mul(prev ^ (prev >> 30))
                .wrapping_add(cast::low_u32(i as u64));
        }
        let (mut i, mut j) = (1, 0);
        for _ in 0..N.max(key.len()) {
            let prev = state[i - 1];
            state[i] = (state[i] ^ (prev ^ (prev >> 30)).wrapping_mul(1_664_525))
                .wrapping_add(key[j])
                .wrapping_add(cast::low_u32(j as u64));
            i += 1;
            j += 1;
            if i >= N {
                state[0] = state[N - 1];
                i = 1;
            }
            if j >= key.len() {
                j = 0;
            }
        }
        for _ in 0..N - 1 {
            let prev = state[i - 1];
            state[i] = (state[i] ^ (prev ^ (prev >> 30)).wrapping_mul(1_566_083_941))
                .wrapping_sub(cast::low_u32(i as u64));
            i += 1;
            if i >= N {
                state[0] = state[N - 1];
                i = 1;
            }
        }
        state[0] = 0x8000_0000;
        Self { state, index: N }
    }

    fn word(&mut self) -> u32 {
        if self.index >= N {
            for k in 0..N {
                let y = (self.state[k] & 0x8000_0000) | (self.state[(k + 1) % N] & 0x7fff_ffff);
                let mag = if y & 1 == 1 { 0x9908_b0df } else { 0 };
                self.state[k] = self.state[(k + M) % N] ^ (y >> 1) ^ mag;
            }
            self.index = 0;
        }
        let mut y = self.state[self.index];
        self.index += 1;
        y ^= y >> 11;
        y ^= (y << 7) & 0x9d2c_5680;
        y ^= (y << 15) & 0xefc6_0000;
        y ^ (y >> 18)
    }

    /// `random()`: 53 random bits scaled into [0, 1).
    pub fn random(&mut self) -> f64 {
        let a = f64::from(self.word() >> 5);
        let b = f64::from(self.word() >> 6);
        (a * 67_108_864.0 + b) / 9_007_199_254_740_992.0
    }

    /// `getrandbits(k)` for 1 <= k <= 64.
    ///
    /// # Panics
    ///
    /// When `k` is outside that range.
    pub fn bits(&mut self, k: u32) -> u64 {
        assert!((1..=64).contains(&k));
        if k <= 32 {
            return u64::from(self.word() >> (32 - k));
        }
        let low = u64::from(self.word());
        low | u64::from(self.word() >> (64 - k)) << 32
    }

    /// `_randbelow(n)`: rejection sampling on the bit length of n.
    ///
    /// # Panics
    ///
    /// When `n` is zero.
    pub fn below(&mut self, n: u64) -> u64 {
        assert!(n > 0);
        let k = 64 - n.leading_zeros();
        loop {
            let r = self.bits(k);
            if r < n {
                return r;
            }
        }
    }

    /// `randrange(start, stop)`.
    pub fn range(&mut self, start: u64, stop: u64) -> u64 {
        start + self.below(stop - start)
    }

    /// `choice(items)`.
    pub fn choice<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[cast::to_usize(self.below(items.len() as u64))]
    }

    /// `choices(items, k=k)` with equal weights.
    #[expect(
        clippy::cast_precision_loss,
        reason = "CPython computes this in double precision; a length is far below 2^53"
    )]
    pub fn choices<T: Copy>(&mut self, items: &[T], k: usize) -> Vec<T> {
        let n = items.len() as f64;
        (0..k)
            .map(|_| items[cast::whole_to_usize((self.random() * n).floor())])
            .collect()
    }

    /// `shuffle(items)`.
    pub fn shuffle<T>(&mut self, items: &mut [T]) {
        for i in (1..items.len()).rev() {
            let j = cast::to_usize(self.below(i as u64 + 1));
            items.swap(i, j);
        }
    }

    /// `sample(population, k)`.
    ///
    /// # Panics
    ///
    /// When `k` exceeds the size of the population.
    #[expect(
        clippy::cast_precision_loss,
        reason = "CPython computes this in double precision; a length is far below 2^53"
    )]
    pub fn sample<T: Copy>(&mut self, population: &[T], k: usize) -> Vec<T> {
        let n = population.len();
        assert!(k <= n);
        // CPython switches from a shrinking pool to a rejection set once the
        // pool would cost more memory than the set. The threshold is its own.
        let mut set_size = 21usize;
        if k > 5 {
            set_size += 4usize.pow(cast::to_u32(cast::whole_to_usize(
                ((k * 3) as f64).log(4.0).ceil(),
            )));
        }
        let mut out = Vec::with_capacity(k);
        if n <= set_size {
            let mut pool = population.to_vec();
            for i in 0..k {
                let j = cast::to_usize(self.below((n - i) as u64));
                out.push(pool[j]);
                pool[j] = pool[n - i - 1];
            }
        } else {
            let mut selected = std::collections::HashSet::new();
            for _ in 0..k {
                let mut j = cast::to_usize(self.below(n as u64));
                while !selected.insert(j) {
                    j = cast::to_usize(self.below(n as u64));
                }
                out.push(population[j]);
            }
        }
        out
    }

    /// `randbytes(n)`: `getrandbits(8 * n)` in little-endian order.
    pub fn bytes(&mut self, n: usize) -> Vec<u8> {
        let mut out = Vec::with_capacity(n + 3);
        let mut left = n * 8;
        while left > 0 {
            let mut word = self.word();
            if left < 32 {
                word >>= 32 - left;
            }
            out.extend_from_slice(&word.to_le_bytes());
            left = left.saturating_sub(32);
        }
        out.truncate(n);
        out
    }
}

#[cfg(test)]
mod tests {
    use super::PyRandom;

    // Expected values come from CPython 3.14; `python3 -c` lines are quoted.
    #[test]
    fn matches_cpython() {
        // random.Random(0).random(), twice
        let mut r = PyRandom::new(0);
        assert_eq!(r.random(), 0.844_421_851_525_048_1);
        assert_eq!(r.random(), 0.757_954_402_940_302_5);
        // r=random.Random(399); [r.randrange(16384) for _ in range(4)]
        let mut r = PyRandom::new(399);
        let drawn: Vec<u64> = (0..4).map(|_| r.range(0, 16384)).collect();
        assert_eq!(drawn, EXPECT_RANGE_399);
        // r=random.Random(7); x=list(range(10)); r.shuffle(x)
        let mut x: Vec<u32> = (0..10).collect();
        PyRandom::new(7).shuffle(&mut x);
        assert_eq!(x, EXPECT_SHUFFLE_7);
        // random.Random(5).sample(range(0,1<<20,4096), 24)[:4] and sample(range(10), 3)
        let population: Vec<u32> = (0..1 << 20).step_by(4096).collect();
        assert_eq!(
            PyRandom::new(5).sample(&population, 24)[..4],
            EXPECT_SAMPLE_5
        );
        let small: Vec<u32> = (0..10).collect();
        assert_eq!(PyRandom::new(5).sample(&small, 3), EXPECT_SMALL_5);
        // random.Random(400).choices(range(12), k=5)
        let items: Vec<u32> = (0..12).collect();
        assert_eq!(PyRandom::new(400).choices(&items, 5), EXPECT_CHOICES_400);
        // random.Random(404).randbytes(7).hex() and getrandbits(64) for seed 2**40+3
        assert_eq!(PyRandom::new(404).bytes(7), EXPECT_BYTES_404);
        assert_eq!(PyRandom::new((1 << 40) + 3).bits(64), EXPECT_BITS_BIG);
    }

    include!("pyrandom_expected.rs");
}
