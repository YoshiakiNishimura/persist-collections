#!/usr/bin/env sh
set -eu

# A warning fails the build, as in lean/check.sh. The shared models must stay
# free of warnings under both Lean versions.
lake build --wfail PersistCollectionsRustProof
