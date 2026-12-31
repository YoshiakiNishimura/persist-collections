#!/usr/bin/env sh
set -eu

check_dir="$(mktemp -d)"
trap 'rm -rf "$check_dir"' EXIT HUP INT TERM

LEAN_PATH="$check_dir" lean -o "$check_dir/Model.olean" Model.lean
LEAN_PATH="$check_dir" lean -o "$check_dir/BPlusTree.olean" BPlusTree.lean
LEAN_PATH="$check_dir" lean -o "$check_dir/BPlusUpdate.olean" BPlusUpdate.lean
LEAN_PATH="$check_dir" lean -o "$check_dir/CowRecovery.olean" CowRecovery.lean
LEAN_PATH="$check_dir" lean -o "$check_dir/CowHistory.olean" CowHistory.lean
LEAN_PATH="$check_dir" lean ConcurrencyContract.lean
LEAN_PATH="$check_dir" lean DurableSessions.lean
LEAN_PATH="$check_dir" lean KeyEvidence.lean
LEAN_PATH="$check_dir" lean ValueRepresentation.lean
LEAN_PATH="$check_dir" lean -o "$check_dir/CowReclaim.olean" CowReclaim.lean
LEAN_PATH="$check_dir" lean -o "$check_dir/CowReuse.olean" CowReuse.lean
LEAN_PATH="$check_dir" lean -o "$check_dir/CowCompact.olean" CowCompact.lean
LEAN_PATH="$check_dir" lean -o "$check_dir/Integrated.olean" Integrated.lean
LEAN_PATH="$check_dir" lean -o "$check_dir/Physical.olean" Physical.lean
LEAN_PATH="$check_dir" lean -o "$check_dir/ByteRecovery.olean" ByteRecovery.lean
LEAN_PATH="$check_dir" lean ByteMaintenance.lean
LEAN_PATH="$check_dir" lean RestrictedApply.lean
LEAN_PATH="$check_dir" lean SnapshotCapture.lean
