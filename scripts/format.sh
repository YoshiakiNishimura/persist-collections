#!/usr/bin/env sh
# Layout checks shared by CI and local runs: the same text must come out of
# every editor and every contributor. Nothing here compiles or tests.
#
#   ./scripts/format.sh          check, and fail on any difference
#   ./scripts/format.sh --fix    rewrite what the tools can rewrite, then check
#
# The settings live next to the files they describe: rustfmt.toml, taplo.toml,
# .markdownlint-cli2.jsonc, .editorconfig (also read by shfmt) and
# .editorconfig-checker.json. Archived measurements, figures, fixtures and
# generated code are excluded there and are never rewritten.
#
# Tools: rustfmt of the pinned toolchain, taplo, shfmt, editorconfig-checker,
# actionlint, zizmor and the shell linter shellcheck, in the versions that
# docs/ci.md lists. markdownlint-cli2 comes from tools/text: run
# `npm ci --prefix tools/text --ignore-scripts` once.
set -eu
cd "$(dirname "$0")/.."

toolchain="${LINT_TOOLCHAIN:-1.100.0}"
fix=false
if [ "${1:-}" = "--fix" ]; then
    fix=true
fi
failed=""

step() {
    echo "==> $*" >&2
    if ! "$@"; then
        failed="$failed
    $*"
    fi
}

markdownlint() {
    if [ -x tools/text/node_modules/.bin/markdownlint-cli2 ]; then
        tools/text/node_modules/.bin/markdownlint-cli2 "$@"
    else
        markdownlint-cli2 "$@"
    fi
}

# Checked here and not yet required: its owner applies the layout first.
pending_rust="proof-kernel/Cargo.toml"

scripts=$(git ls-files '*.sh')

if $fix; then
    for manifest in Cargo.toml tools/bench/Cargo.toml tools/proof-map/Cargo.toml; do
        step cargo +"$toolchain" fmt --manifest-path "$manifest"
    done
    step taplo fmt
    step markdownlint --fix
    # shellcheck disable=SC2086 # One argument per script.
    step shfmt -w $scripts
fi

for manifest in Cargo.toml tools/bench/Cargo.toml tools/proof-map/Cargo.toml; do
    step cargo +"$toolchain" fmt --manifest-path "$manifest" --check
done
step taplo fmt --check
step markdownlint
# shellcheck disable=SC2086
step shfmt -d $scripts
# shellcheck disable=SC2086
step shellcheck $scripts
# Line endings, final newline, trailing whitespace and character set of every
# text file, including the Lean sources. Some packages name the program ec.
if command -v editorconfig-checker >/dev/null 2>&1; then
    step editorconfig-checker
else
    step ec
fi
step actionlint
step zizmor --offline --quiet .github/workflows

# Reports that do not fail the run.
for manifest in $pending_rust; do
    if ! cargo +"$toolchain" fmt --manifest-path "$manifest" --check >/dev/null 2>&1; then
        echo "report: $manifest is not formatted yet" >&2
    fi
done
# shellcheck disable=SC2016 # The dollar sign belongs to awk.
long=$(git ls-files '*.lean' ':!verification/lean/Generated' | xargs awk 'length($0) > 100' | wc -l)
echo "report: $long lines of Lean are longer than 100 columns" >&2

if [ -n "$failed" ]; then
    echo "Layout checks failed:$failed" >&2
    exit 1
fi
