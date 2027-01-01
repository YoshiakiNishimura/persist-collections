//! Integer conversions that say what they assume.
//!
//! `as` converts silently: a key above `i64::MAX` becomes negative, a negative
//! count becomes a huge length. The functions here either cannot lose a value
//! or stop the program with the value that did not fit. A measured program may
//! call them inside a timed region: each is generic or `#[inline]`, and a
//! conversion that cannot fail on the target, such as `u64` to `usize` on a
//! 64-bit machine, compiles to nothing.
//!
//! The two `low_*` functions are for the places that want the low bits on
//! purpose: byte patterns, hashes and the halves of a seed.

use std::fmt::Debug;

#[inline]
#[track_caller]
fn fit<T: Copy + Debug + TryInto<U>, U>(value: T, target: &str) -> U {
    match value.try_into() {
        Ok(converted) => converted,
        Err(_) => out_of_range(&value, target),
    }
}

#[cold]
#[inline(never)]
#[track_caller]
fn out_of_range(value: &dyn Debug, target: &str) -> ! {
    panic!("{value:?} does not fit {target}")
}

/// An index, length or capacity.
///
/// # Panics
///
/// When `value` is negative or too large.
#[inline]
#[track_caller]
pub fn to_usize<T: Copy + Debug + TryInto<usize>>(value: T) -> usize {
    fit(value, "usize")
}

/// A count or a key.
///
/// # Panics
///
/// When `value` is negative or too large.
#[inline]
#[track_caller]
pub fn to_u64<T: Copy + Debug + TryInto<u64>>(value: T) -> u64 {
    fit(value, "u64")
}

/// A value for a signed column or a signed coordinate.
///
/// # Panics
///
/// When `value` is too large.
#[inline]
#[track_caller]
pub fn to_i64<T: Copy + Debug + TryInto<i64>>(value: T) -> i64 {
    fit(value, "i64")
}

/// A small count, such as a row of a chart.
///
/// # Panics
///
/// When `value` is negative or too large.
#[inline]
#[track_caller]
pub fn to_u32<T: Copy + Debug + TryInto<u32>>(value: T) -> u32 {
    fit(value, "u32")
}

/// The low byte of `value`, on purpose.
#[inline]
#[must_use]
pub const fn low_u8(value: u64) -> u8 {
    value.to_le_bytes()[0]
}

/// The low 32 bits of `value`, on purpose.
#[inline]
#[must_use]
pub const fn low_u32(value: u64) -> u32 {
    let bytes = value.to_le_bytes();
    u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]])
}

/// The integer part of a finite, non-negative `value` below 2^53, as an index.
///
/// # Panics
///
/// On any other value: a NaN, a negative number or a fraction would otherwise
/// turn into a plausible index.
#[inline]
#[track_caller]
#[expect(
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    reason = "the range and the absence of a fraction are checked first"
)]
pub fn whole_to_usize(value: f64) -> usize {
    const EXACT: f64 = 9_007_199_254_740_992.0;
    assert!(
        (0.0..EXACT).contains(&value) && value.fract() == 0.0,
        "{value} is not a whole number in 0..2^53"
    );
    value as usize
}

/// The integer part of a finite `value` of magnitude below 2^53 with no fraction.
///
/// # Panics
///
/// On any other value.
#[inline]
#[track_caller]
#[expect(
    clippy::cast_possible_truncation,
    reason = "the range and the absence of a fraction are checked first"
)]
pub fn whole_to_i64(value: f64) -> i64 {
    const EXACT: f64 = 9_007_199_254_740_992.0;
    assert!(
        value.abs() < EXACT && value.fract() == 0.0,
        "{value} is not a whole number of magnitude below 2^53"
    );
    value as i64
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn conversions_keep_values_that_fit() {
        assert_eq!(to_usize(7u64), 7);
        assert_eq!(to_usize(7i64), 7);
        assert_eq!(to_u64(7i64), 7);
        assert_eq!(to_u64(7u128), 7);
        assert_eq!(to_i64(u64::from(u32::MAX)), 4_294_967_295);
        assert_eq!(to_u32(7usize), 7);
        assert_eq!(whole_to_usize(12.0), 12);
        assert_eq!(whole_to_i64(-12.0), -12);
    }

    #[test]
    fn low_bits_are_the_low_bits() {
        assert_eq!(low_u8(0x1234), 0x34);
        assert_eq!(low_u32(0x1_2345_6789), 0x2345_6789);
    }

    #[test]
    #[should_panic(expected = "-1 does not fit usize")]
    fn a_negative_index_stops_the_program() {
        to_usize(-1i64);
    }

    #[test]
    #[should_panic(expected = "does not fit i64")]
    fn a_key_above_the_signed_range_stops_the_program() {
        to_i64(u64::MAX);
    }

    #[test]
    #[should_panic(expected = "is not a whole number")]
    fn a_fraction_is_not_an_index() {
        whole_to_usize(1.5);
    }
}
