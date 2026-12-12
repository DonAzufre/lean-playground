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
      ``A36.mixing_iff_of_lt_33,
      ``A36.Balance.balance, ``A36.Balance.allLevels, ``A36.algebraic_zero_ratio,
      ``A36.fourier_cut, ``A36.face, ``A36.witness_of_mixing,
      ``A36.ThreePrime.collapsePower, ``A36.ThreePrime.transfer, ``A36.ThreePrime.algebraic,
      ``A36.noMixing_three_mul_primePow, ``A36.noMixing33,
      ``A36.Cycle35.count, ``A36.Cycle35.transfer, ``A36.Cycle35.algebraic, ``A36.noMixing35,
      ``A36.FiveThree.impossible, ``A36.Ternary.transfer, ``A36.FiveThree.algebraic,
      ``A36.noMixing_five_mul_three_pow, ``A36.noMixing45, ``A36.noMixing_supported,
      ``A36.noMixing_of_lt_55, ``A36.mixing_iff_of_lt_55,
      ``linearIndependent_exp', ``A36.transition_ne_zero_of_algebraic,
      ``A36.transcendental_probability, ``A36.cycleGraph_transcendental_probability,
      ``A36.mixing_time_transcendental,
      ``A36.complementary_cut, ``A36.not_both_algebraic_of_odd, ``A36.split_of_uniform,
      ``A36.noMixing_of_no_split, ``A36.cycleGraph_mixing_iff_of_lt_55,
      ``A36.Flags.prime_uncertainty, ``A36.Flags.mds_bound, ``A36.Flags.to_grid,
      ``A36.Flags.coordinates, ``A36.Flags.primitive_bound, ``A36.Flags.trace_bound,
      ``A36.Flags.fiber, ``A36.Flags.cone, ``A36.Flags.residue_rank,
      ``A36.Flags.refine_independent, ``A36.Flags.infinity, ``A36.Flags.extremes,
      ``A36.Flags.collapse, ``A36.Flags.trim, ``A36.Flags.capacity, ``A36.Flags.dimension,
      ``A36.Flags.prime_obstruction, ``A36.Flags.no_two, ``A36.Flags.efron_stein,
      ``A36.Flags.pair_bound, ``A36.Flags.triple_bound, ``A36.Flags.no_three,
      ``A36.prime_factors_of_mixing, ``A36.noMixing_three_factors,
      ``A36.cycleGraph_noMixing_three_factors, ``A36.noMixing_of_lt_1155,
      ``A36.mixing_iff_of_lt_1155, ``A36.cycleGraph_mixing_iff_of_lt_1155,
      ``A36.remaining_of_mixing,
      ``A36.Tangent.adjacent_ratio, ``A36.Tangent.distinct_adjacent, ``A36.Tangent.prescribe,
      ``A36.Tangent.full_isotropic, ``A36.Tangent.rank_bound,
      ``A36.HalfRank.spectrum, ``A36.HalfRank.freq_sep, ``A36.HalfRank.monomials,
      ``A36.HalfRank.doubling, ``A36.HalfRank.packing, ``A36.HalfRank.propagation,
      ``A36.HalfRank.growth, ``A36.HalfRank.counting, ``A36.HalfRank.digits,
      ``A36.HalfRank.small_values, ``A36.HalfRank.lattice_lower, ``A36.HalfRank.phase_lower,
      ``A36.HalfRank.phase_basis, ``A36.rank_interval_of_mixing,
      ``A36.PrimeGrid.necessary, ``A36.Cycle35.exists_exact_neg_full,
      ``A36.FiveRows.width_odd, ``A36.FiveRows.rows_strong,
      ``A36.Cycle55.histogram, ``A36.Cycle55.count_impossible,
      ``A36.Cycle55.impossible, ``A36.Cycle55.algebraic, ``A36.noMixing55,
      ``A36.Ternary.algebraic, ``A36.SevenThree.minor, ``A36.SevenThree.impossible,
      ``A36.SevenThree.algebraic, ``A36.noMixing63, ``A36.noMixing_of_lt_65,
      ``A36.mixing_iff_of_lt_65, ``A36.cycleGraph_mixing_iff_of_lt_65,
      ``A36.ThreePrime.two_ends, ``A36.ThreePrime.slice_capacity,
      ``A36.Ternary.reduction, ``A36.Ternary.block_moments, ``A36.SevenThree.mode,
      ``A36.SevenThree.label_pair, ``A36.SevenThree.constraint, ``A36.SevenThree.classify,
      ``A36.SevenThree.extreme_bounds, ``A36.SevenThree.collision,
      ``A36.SevenThree.paired_algebraic, ``A36.noMixing_seven_mul_three_pow,
      ``A36.layer_pairing, ``A36.top_pairing, ``A36.FiveRows.bounds,
      ``A36.ThreePrime.grid_slices_pair, ``A36.Cycle65.support_cases, ``A36.Cycle65.coeff_ratio,
      ``A36.Cycle65.all_odd, ``A36.Cycle65.quadratic, ``A36.Cycle65.odd,
      ``A36.Cycle65.paley, ``A36.Cycle65.paired, ``A36.Cycle65.joint,
      ``A36.Cycle65.opposite_sparse, ``A36.Cycle65.reduced_shape, ``A36.Cycle65.classify,
      ``A36.Cycle65.algebraic, ``A36.noMixing65, ``A36.noMixing_of_lt_77,
      ``A36.mixing_iff_of_lt_77, ``A36.cycleGraph_mixing_iff_of_lt_77] do
    let deps ← collectAxioms decl
    let extra := deps.filter fun a => !standard.contains a
    unless extra.isEmpty do
      throwError "{decl} uses extra axioms {extra}"
    logInfo m!"{decl} uses {deps}"
