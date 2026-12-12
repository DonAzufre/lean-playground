#!/usr/bin/env bash
# Run all checks locally. No remote jobs are created.
set -euo pipefail
cd "$(dirname "$0")/../.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lake build
report=$(lake env lean checks/E17.lean) || { printf '%s\n' "$report" >&2; exit 1; }
printf '%s\n' "$report"
expected=$(grep -c '^#print axioms ' checks/E17.lean)
actual=$(printf '%s\n' "$report" | grep -cF 'depends on axioms: [propext, Classical.choice, Quot.sound]' || true)
if [[ "$actual" != "$expected" || "$expected" == 0 ]]; then
  echo "Expected $expected standard axiom reports, got $actual." >&2
  exit 1
fi
python3 -I -S -B scripts/e17/verify.py scripts/e17/chain.json
printf 'Checked %s declarations and the rational certificate.\n' "$actual"
