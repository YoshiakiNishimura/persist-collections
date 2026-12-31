//! Environment switches of the measured programs.
//!
//! A measured program selects an optional code path when a `PC_*` variable is
//! set. An arm of an experiment is therefore a set of switches added to a
//! base environment that has none; this module names the switches shared by
//! several drivers and applies a set to an environment.
use crate::process::Environment;

/// A variable and the value an arm gives it.
pub type Switch = (&'static str, &'static str);

/// Touch the first byte of each new fixed-size spare log file when it is
/// prepared, so the first write after a rotation does not fault it in.
pub const PRIME_SPARE: Switch = ("PC_PRIME_SPARE", "1");
/// Keep the decoded pages of the previous root across a log rotation.
pub const INHERIT: Switch = ("PC_INHERIT", "1");
/// Read the frozen log through a memory mapping instead of positioned reads.
pub const FROZEN_MAP: Switch = ("PC_FROZEN_MAP", "1");
/// Print cumulative cache counters on standard error after each step.
pub const POINT_STATS: Switch = ("PC_POINT_STATS", "1");
/// Print the cache events of every single read on standard error.
pub const POINT_CLASSES: Switch = ("PC_POINT_CLASSES", "1");

/// `base` with every switch of the set added.
pub fn apply(base: &Environment, switches: &[Switch]) -> Environment {
    switches
        .iter()
        .fold(base.clone(), |env, (name, value)| env.with(name, value))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_switch_set_extends_the_base_and_leaves_it_unchanged() {
        let base = Environment::default().with("TMPDIR", "/data");
        let arm = apply(&base, &[PRIME_SPARE, INHERIT]);
        assert_eq!(arm.get("PC_PRIME_SPARE").unwrap(), "1");
        assert_eq!(arm.get("PC_INHERIT").unwrap(), "1");
        assert_eq!(arm.get("TMPDIR").unwrap(), "/data");
        assert!(arm.get("PC_FROZEN_MAP").is_none());
        assert!(base.get("PC_INHERIT").is_none());
        assert_eq!(apply(&base, &[]).get("TMPDIR").unwrap(), "/data");
    }
}
