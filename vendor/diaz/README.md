# Transcendence theorems in Lean

## Gelfond–Schneider

These 14 files in `Diaz/Mirror` are the transitive closure of
[`GelfondSchneider.gelfond_schneider`](https://github.com/carlok/diaz-modulus-lean/blob/794a368f65573656bfbeeda7c4fd41bc1458f51d/Diaz/Mirror/gelfond_schneider.lean)
from [carlok/diaz-modulus-lean](https://github.com/carlok/diaz-modulus-lean/tree/794a368f65573656bfbeeda7c4fd41bc1458f51d)
at commit `794a368f65573656bfbeeda7c4fd41bc1458f51d`, distributed under the
[Apache License 2.0](LICENSE). The [upstream attribution](https://github.com/carlok/diaz-modulus-lean/blob/794a368f65573656bfbeeda7c4fd41bc1458f51d/docs/classical-theorems.md)
credits M. Karatarakis and F. Wiedijk. The original Prove2Me archive references in
each file refer to paths in the upstream repository.

We replaced the blanket `public import Mathlib` in each mirrored file with
focused imports, including modules already available through other dependencies.
This lets Lake build the proof from source without building all of Mathlib.
The upstream statements and arguments are unchanged. In `expPoly_ne_zero`
we updated the two deprecated `push_neg` calls to `push Not`. In
`rho_house_le` and `system_entry_house_le` we replaced the deprecated
`house_pow_le` by its Mathlib definition, `(house_pow _ _).le`.
`Diaz.lean` is the local library entry point.

The root Lake configuration pins Lean and Mathlib to v4.36.0.
Run `lake build Diaz` from the repository root to build this library on its own.
The A36 axiom audit also checks the imported theorem.

## Lindemann–Weierstrass

[`Diaz/LindemannWeierstrass.lean`](Diaz/LindemannWeierstrass.lean) comes from
[the same pinned revision](https://github.com/carlok/diaz-modulus-lean/blob/794a368f65573656bfbeeda7c4fd41bc1458f51d/Diaz/LindemannWeierstrass.lean).
It contains Yuyang Zhao's proof as ported by that project from
[Mathlib PR 28013](https://github.com/leanprover-community/mathlib4/pull/28013).
We added a provenance comment and replaced the blanket Mathlib import with
six specific imports. The A36 probability theorem uses `linearIndependent_exp'`,
the finite form of linear independence of exponentials of distinct algebraic
numbers over the algebraic numbers.
