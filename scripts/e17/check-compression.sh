#!/usr/bin/env bash
# Check just the separate numerical implication, with its explicit premise.
set -euo pipefail
cd "$(dirname "$0")/../.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lake build LeanPlayground.E17.MergeImplication
lake env lean checks/E17Compression.lean
