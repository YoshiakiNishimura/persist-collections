#!/usr/bin/env sh
# Public items without documentation may not increase. The allowed number of
# each crate is in scripts/missing-docs.allowed; it goes down as items gain
# documentation and never up. When it reaches zero the lint moves to
# Cargo.toml as a plain `deny`.
#
#   scripts/missing-docs.sh          compare with the allowed numbers
#   scripts/missing-docs.sh --list   also print the count of each file
#   scripts/missing-docs.sh --lower  write the measured numbers where they are lower
set -eu
cd "$(dirname "$0")/.."

toolchain="${LINT_TOOLCHAIN:-1.100.0}"
allowed_file=scripts/missing-docs.allowed
mode="${1:-}"

# One line per undocumented public item: `path:line:column: warning: missing ...`.
# A crate that does not compile has no count, so the build must succeed.
measure() {
    if ! output="$(cargo +"$toolchain" rustc --quiet --locked --lib --all-features \
        --manifest-path "$1" --message-format=short -- -W missing_docs 2>&1)"; then
        printf '%s\n' "$output" >&2
        exit 1
    fi
    printf '%s\n' "$output" | grep ': warning: missing documentation for ' || true
}

status=0
lowered=""
while read -r manifest allowed; do
    case "$manifest" in '' | '#'*) continue ;; esac
    found="$(measure "$manifest")" || exit 1
    count="$(printf '%s' "$found" | grep -c . || true)"
    echo "$manifest: $count undocumented public items, $allowed allowed"
    if [ "$mode" = --list ]; then
        printf '%s\n' "$found" | cut -d: -f1 | sort | uniq -c | sort -k1,1nr -k2
    fi
    if [ "$count" -gt "$allowed" ]; then
        echo "  $((count - allowed)) more than allowed: document the new public items" >&2
        status=1
    elif [ "$count" -lt "$allowed" ]; then
        echo "  $((allowed - count)) fewer than allowed: lower the number with --lower"
        allowed="$count"
    fi
    lowered="$lowered$manifest $allowed
"
done <"$allowed_file"

if [ "$mode" = --lower ] && [ "$status" -eq 0 ]; then
    {
        sed -n '/^#/p' "$allowed_file"
        printf '%s' "$lowered"
    } >"$allowed_file.new"
    mv "$allowed_file.new" "$allowed_file"
fi
exit "$status"
