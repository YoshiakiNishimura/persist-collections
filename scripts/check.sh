#!/usr/bin/env sh
# Warning gates shared by CI and local runs. They compile and lint only; run
# `cargo test` separately. LINT_TOOLCHAIN overrides the pinned toolchain, for
# example LINT_TOOLCHAIN=stable to preview lints before raising the pin.
set -eu
cd "$(dirname "$0")/.."

toolchain="${LINT_TOOLCHAIN:-1.100.0}"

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

step() {
    echo "==> $*" >&2
    "$@"
}

step cargo +"$toolchain" fmt --check
# Every feature combination of the library, including none and mmap alone.
RUSTFLAGS="-D warnings" step cargo +"$toolchain" hack check --locked --lib --feature-powerset
step cargo +"$toolchain" clippy --locked --all-features --all-targets -- -D warnings
RUSTDOCFLAGS="-D warnings" step cargo +"$toolchain" doc --locked --no-deps --all-features
