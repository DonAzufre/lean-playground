#!/usr/bin/env bash
# Check the unassisted rate transfer and the two numerical lower bounds.
set -euo pipefail
cd "$(dirname "$0")/../.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lake build LeanPlayground.E17.MergeBounds
bash scripts/e17/audit.sh checks/E17Compression.lean
