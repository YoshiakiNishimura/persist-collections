#!/usr/bin/env sh
# Warning gates shared by CI and local runs. They compile and lint only; run
# `cargo test` separately. LINT_TOOLCHAIN overrides the pinned toolchain, for
# example LINT_TOOLCHAIN=stable to preview lints before raising the pin.
set -eu
cd "$(dirname "$0")/.."

toolchain="${LINT_TOOLCHAIN:-1.100.0}"
# The minimum supported Rust version is declared once, in Cargo.toml.
msrv="$(sed -n 's/^rust-version = "\(.*\)"$/\1/p' Cargo.toml)"

if ! command -v cargo-hack >/dev/null 2>&1; then
    echo "cargo-hack is required: cargo install --locked cargo-hack" >&2
    exit 1
fi
# Install a missing toolchain or component without updating a complete one.
if command -v rustup >/dev/null 2>&1 && {
    ! rustup run "$toolchain" cargo clippy --version >/dev/null 2>&1 ||
        ! rustup run "$toolchain" cargo fmt --version >/dev/null 2>&1
}; then
    rustup toolchain install "$toolchain" --profile minimal \
        --component clippy --component rustfmt --no-self-update
fi
if command -v rustup >/dev/null 2>&1 &&
    ! rustup run "$msrv" cargo --version >/dev/null 2>&1; then
    rustup toolchain install "$msrv" --profile minimal --no-self-update
fi

step() {
    echo "==> $*" >&2
    "$@"
}

step cargo +"$toolchain" fmt --check
# Every feature combination of the library, including none and mmap alone.
# The library also keeps items no more visible than they are reachable and
# paths no longer than needed.
RUSTFLAGS="-D warnings -D unreachable_pub -D unused_qualifications" \
    step cargo +"$toolchain" hack check --locked --lib --feature-powerset
# Cargo.toml adds the lints beyond Clippy's defaults: a SAFETY comment above
# every unsafe block, and the pedantic group one lint at a time.
step cargo +"$toolchain" clippy --locked --all-features --all-targets -- -D warnings
RUSTDOCFLAGS="-D warnings" step cargo +"$toolchain" doc --locked --no-deps --all-features
# Public items without documentation may not increase.
LINT_TOOLCHAIN="$toolchain" step ./scripts/missing-docs.sh
# The declared minimum must still build every target, including tests and examples.
step cargo +"$msrv" check --locked --all-features --all-targets
