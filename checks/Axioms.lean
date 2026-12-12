module

import LeanPlayground
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! # Fail the check on any axiom beyond Lean's standard three -/

open Lean

run_cmd do
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``A36.Cycle21.classification, ``A36.Cycle21.eliminate,
      ``A36.Patterns.no_survivor_fifteen, ``A36.PrimePower.sparse_product_not_dvd,
      ``A36.uniform_iff, ``A36.uniform_three, ``A36.uniform_four] do
    let deps ← collectAxioms decl
    let extra := deps.filter fun a => !standard.contains a
    unless extra.isEmpty do
      throwError "{decl} uses extra axioms {extra}"
    logInfo m!"{decl} uses {deps}"
