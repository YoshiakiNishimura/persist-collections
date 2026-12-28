#!/bin/sh
set -eu
cd "$(dirname "$0")"
: "${CARGO_TARGET_DIR:=$PWD/target}"
export CARGO_TARGET_DIR
cargo build --locked --release
work=$(mktemp -d)
trap 'rm -f "$work/rss"; rmdir "$work"' EXIT
printf 'engine,rows,load_ms,get_10k_ms,update_10k_ms,reopen_ms,file_bytes,peak_kib\n'
if [ "$#" -eq 0 ]; then set -- pc-row pc pc-pin pc-fast sqlite redb; fi
for engine do
    for n in 10000 1000000 10000000; do
        row=$(/usr/bin/time -f %M -o "$work/rss" "$CARGO_TARGET_DIR/release/persist-bench" "$engine" "$n")
        printf '%s,%s\n' "$row" "$(cat "$work/rss")"
        [ "$engine" != pc-row ] || break
    done
done
