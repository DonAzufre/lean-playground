#!/usr/bin/env bash
# Run one set of statements and verify each requested declaration by name.
set -euo pipefail
cd "$(dirname "$0")/../.."
file=${1:?missing Lean check file}
report=$(lake env lean "$file") || { printf '%s\n' "$report" >&2; exit 1; }
printf '%s\n' "$report"
mapfile -t names < <(awk '/^#print axioms / {print $3}' "$file")
if (( ${#names[@]} == 0 )); then
  echo "No axiom reports requested in $file." >&2
  exit 1
fi
for name in "${names[@]}"; do
  if ! grep -Fxq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" <<<"$report"; then
    echo "Missing or unexpected axiom report for $name." >&2
    exit 1
  fi
done
printf 'Checked %s declarations in %s.\n' "${#names[@]}" "$file"
