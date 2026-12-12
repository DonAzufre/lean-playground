module

import LeanPlayground
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! # Fail the check on any axiom beyond Lean's standard three -/

open Lean

run_cmd do
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``A36.Cycle21.survivors_exactly_twelve, ``A36.Cycle21.classification, ``A36.Cycle21.eliminate,
      ``A36.Patterns.no_survivor_fifteen, ``A36.PrimePower.sparse_product_not_dvd,
      ``A36.adjacency_cycleGraph, ``A36.NoMixing.cycleGraph,
      ``A36.transition_apply, ``A36.transition_uniform_iff,
      ``A36.uniform_iff, ``A36.uniform_three, ``A36.uniform_four,
      ``A36.PrimePower.algebraic, ``A36.Patterns.algebraic,
      ``A36.algebraic_of_uniform_primePow, ``A36.algebraic_of_uniform_twentyOne,
      ``A36.algebraic_of_uniform_fifteen, ``A36.even_algebraic, ``A36.no_uniform_six,
      ``A36.ideal25_uniform, ``A36.not_phase_ideal25, ``A36.not_both_ratios_of_odd,
      ``A36.time_eq_zero_of_algebraic, ``GelfondSchneider.gelfond_schneider,
      ``A36.noMixing_of_patterns, ``A36.noMixing_primePow, ``A36.noMixing_even,
      ``A36.noMixing15, ``A36.noMixing21, ``A36.noMixing25, ``A36.noMixing_of_lt_33,
      ``A36.cycleGraph_noMixing, ``A36.mixing_three, ``A36.mixing_four,
      ``A36.mixing_iff_of_lt_33] do
    let deps ← collectAxioms decl
    let extra := deps.filter fun a => !standard.contains a
    unless extra.isEmpty do
      throwError "{decl} uses extra axioms {extra}"
    logInfo m!"{decl} uses {deps}"
