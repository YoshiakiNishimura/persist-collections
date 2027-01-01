#!/usr/bin/env sh
set -eu
cd "$(dirname "$0")"
# Keep one manifest for Lake and CI. Fail if a new top-level model was omitted.
for file in *.lean; do
    if ! grep -Fq "\"${file%.lean}\"" lakefile.toml; then
        echo "Missing Lake root for $file" >&2
        exit 1
    fi
done
# A warning fails the build: an unused variable or simp argument, a deprecated
# name, an experimental tactic. Fix the proof instead of silencing the linter.
exec lake build --wfail
