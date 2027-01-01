#!/usr/bin/env sh
# Runs the library's unit tests under Miri, one process per test, and reports
# what Miri could and could not check. It looks for undefined behaviour, data
# races and leaks in code that the ordinary tests only execute.
#
#   ./scripts/miri.sh              every unit test
#   ./scripts/miri.sh checksum     tests whose name contains "checksum"
#
# No test is skipped by a list. Each test ends in one of four states:
#
#   ok           Miri ran the test to the end and found nothing.
#   unsupported  The test called an operating system function that Miri does
#                not emulate, such as fsync on a directory. Nothing was checked
#                after that call.
#   timeout      The test did not finish in MIRI_TEST_SECONDS (default 180).
#                The interpreter is several hundred times slower than the
#                compiled test.
#   failed       Anything else: undefined behaviour, a data race, a leak or a
#                failed assertion. Only this state makes the script fail.
#
# MIRI_TOOLCHAIN picks the nightly (default nightly), MIRI_JOBS the number of
# tests run at once (default: the number of processors), MIRI_OUT the folder
# for the per-test logs and results.tsv (default target/miri-report).
set -eu
cd "$(dirname "$0")/.."

toolchain="${MIRI_TOOLCHAIN:-nightly}"
seconds="${MIRI_TEST_SECONDS:-180}"
out="${MIRI_OUT:-target/miri-report}"
# Tests create temporary folders and read the clock.
export MIRIFLAGS="${MIRIFLAGS:--Zmiri-disable-isolation}"

if [ "${1:-}" = "--one" ]; then
    name="$2"
    log="$out/$(printf %s "$name" | tr ':' '_').log"
    start=$(date +%s)
    status=0
    timeout "$seconds" cargo +"$toolchain" miri test --quiet --lib --all-features -- \
        --exact "$name" >"$log" 2>&1 || status=$?
    elapsed=$(($(date +%s) - start))
    reason=""
    if [ "$status" -eq 0 ]; then
        state="ok"
    elif [ "$status" -eq 124 ]; then
        state="timeout"
    elif reason=$(grep -m1 -o 'unsupported operation: .*' "$log"); then
        state="unsupported"
    else
        state="failed"
        reason=$(grep -m1 -E 'Undefined Behavior|Data race|memory leaked|panicked at|^Error' "$log" || true)
    fi
    printf '%s\t%s\t%s\t%s\n' "$state" "$elapsed" "$name" "$reason"
    exit 0
fi

mkdir -p "$out"
# Build once, so that the parallel runs below only execute.
cargo +"$toolchain" miri test --quiet --lib --all-features --no-run
cargo +"$toolchain" miri test --quiet --lib --all-features -- --list "${1:-}" 2>/dev/null |
    sed -n 's/: test$//p' >"$out/tests.txt"

MIRI_TOOLCHAIN="$toolchain" MIRI_TEST_SECONDS="$seconds" MIRI_OUT="$out" \
    xargs -a "$out/tests.txt" -d '\n' -n 1 -P "${MIRI_JOBS:-$(nproc)}" "$0" --one |
    sort >"$out/results.tsv"

total=$(wc -l <"$out/tests.txt")
echo "Miri: $total unit tests"
cut -f1 "$out/results.tsv" | sort | uniq -c
for state in failed unsupported timeout; do
    if grep -q "^$state	" "$out/results.tsv"; then
        echo
        echo "== $state"
        grep "^$state	" "$out/results.tsv" | cut -f3,4
    fi
done
if grep -q '^failed	' "$out/results.tsv"; then
    exit 1
fi
