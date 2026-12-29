#!/bin/bash
# Run only disposable benchmark builds. Never open an existing store.
set -euo pipefail
cd "$(dirname "$0")/../.."
work=$(realpath "$(mktemp -d)")
trap 'rm -rf -- "$work"' EXIT
git archive HEAD Cargo.toml README.md src examples proof-kernel tools/bench | tar -x -C "$work"
cd "$work"
export TMPDIR="$work"
export CARGO_TARGET_DIR="$work/target"
for width in 16 32 64; do
    for file in src/durable_bplus_tree.rs proof-kernel/src/lib.rs; do
        grep -Eq 'const FANOUT: usize = [0-9]+;' "$file"
        sed -Ei "s/const FANOUT: usize = [0-9]+;/const FANOUT: usize = $width;/" "$file"
    done
    cargo build --release --locked --manifest-path tools/bench/Cargo.toml
    cp target/release/persist-bench "bench-$width"
done
echo 'engine,rows,load_ms,get_10k_ms,update_10k_ms,reopen_ms,file_bytes'
for n in 1000000 10000000; do
    for order in '16 32 64' '64 32 16' '32 64 16' '16 64 32' '64 16 32' '32 16 64'; do
        for width in $order; do
            "./bench-$width" pc-fast "$n" | sed "s/^pc-fast,/width-$width,/"
        done
    done
done
