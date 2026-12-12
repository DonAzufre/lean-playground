#!/usr/bin/env bash
# Run all checks locally. No remote jobs are created.
set -euo pipefail
cd "$(dirname "$0")/../.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lake build
bash scripts/e17/audit.sh checks/E17.lean
bash scripts/e17/audit.sh checks/E17Compression.lean
bash scripts/e17/audit.sh checks/E17Finite.lean
python3 -I -S -B scripts/e17/verify.py scripts/e17/chain.json
python3 -I -S -B scripts/e17/swap.py
python3 -I -S -B scripts/e17/verify_dim4.py
python3 -I -S -B scripts/e17/grid.py --check
