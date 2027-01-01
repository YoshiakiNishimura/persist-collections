#!/usr/bin/env sh
set -eu

release="nightly-2026.11.28-b434e6e"
archive_name="aeneas-linux-x86_64.tar.gz"
archive_sha256="76e94f459aadbe7b36403078d08f6e26618ed7ab86a10887d2de7cb2233e5a89"
rust_toolchain="nightly-2026-11-25"
namespace="PersistCollectionsProofKernel"

if command -v rustup >/dev/null 2>&1; then
    rustup_bin=$(command -v rustup)
elif [ -x "$HOME/.cargo/bin/rustup" ]; then
    rustup_bin="$HOME/.cargo/bin/rustup"
else
    echo "rustup is required to run the Rust-to-Lean extraction" >&2
    exit 1
fi
PATH=$(dirname -- "$rustup_bin"):$PATH
export PATH

script_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo_dir=$(dirname -- "$script_dir")
work_dir=$(mktemp -d)

cleanup() {
    rm -rf "$work_dir"
}
trap cleanup EXIT HUP INT TERM

archive="$work_dir/$archive_name"
tools_dir="$work_dir/tools"
llbc="$work_dir/proof-kernel.llbc"
generated="$work_dir/lean"

curl --proto '=https' --tlsv1.2 --location --fail --silent --show-error \
    "https://github.com/AeneasVerif/aeneas/releases/download/$release/$archive_name" \
    --output "$archive"
printf '%s  %s\n' "$archive_sha256" "$archive" | sha256sum --check --status
mkdir -p "$tools_dir" "$generated"
tar -xzf "$archive" -C "$tools_dir"

"$rustup_bin" toolchain install "$rust_toolchain" --profile minimal \
    --component rust-src --component rustc-dev --component llvm-tools \
    --component miri >/dev/null

(
    cd "$repo_dir/proof-kernel"
    RUSTUP_TOOLCHAIN="$rust_toolchain" \
        "$tools_dir/charon" cargo --preset=aeneas --dest-file "$llbc"
)

"$tools_dir/aeneas" -backend lean \
    -namespace "$namespace" \
    -dest "$generated" \
    -subdir Generated \
    -split-files \
    -abort-on-error \
    -warnings-as-errors \
    "$llbc"

# Generated definitions use only the Aeneas Rust runtime model. Avoid importing
# Aeneas' command, extraction, tactic, and test modules into the proof build.
sed -i 's/^public import Aeneas$/public import Aeneas.Std/' \
    "$generated/Generated/Types.lean" \
    "$generated/Generated/Funs.lean"
sed -i '/^public import Aeneas.Std$/a public import Aeneas.Data.Discriminant' \
    "$generated/Generated/Types.lean"

sed -i '/^public import Aeneas.Std$/a public import Aeneas.Tactic.RustAttributes' "$generated/Generated/Funs.lean"

if [ "${1:-}" = "--check" ]; then
    cmp "$generated/Generated/Types.lean" "$repo_dir/verification/lean/Generated/Types.lean"
    cmp "$generated/Generated/Funs.lean" "$repo_dir/verification/lean/Generated/Funs.lean"
    exit 0
fi

cp "$generated/Generated/Types.lean" "$repo_dir/verification/lean/Generated/Types.lean"
cp "$generated/Generated/Funs.lean" "$repo_dir/verification/lean/Generated/Funs.lean"
