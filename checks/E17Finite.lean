module

import LeanPlayground.E17
open E17 Matrix
open scoped ComplexOrder

/-- All short exact SEP transformations, with the target and alternatives expanded. -/
example (d n k : ℕ) (hd : 2 ≤ d) (hn : n ≤ 2) :
    (∃ (I : Type) (_ : Fintype I) (A B : I → Matrix (Fin (2^k)) (word d n) ℂ),
      ProductTP A B ∧ (∑ i, act (A i) (B i) (copies d n)) = bellProj (Fin (2^k))) ↔
    k = 0 ∨ (d = 2 ∧ k ≤ n) ∨ (d = 3 ∧ n = 2 ∧ k = 1) :=
  short_sep_iff hd hn

example (d : ℕ) (hd : 2 ≤ d) :
    (∃ (I : Type) (_ : Fintype I) (A B : I → Matrix (Fin 2) (word d 2) ℂ),
      ProductTP A B ∧ (∑ i, act (A i) (B i) (copies d 2)) = bellProj (Fin 2)) ↔ d ≤ 3 :=
  two_copy_sep_iff hd

/-- A single lower bound works simultaneously at all dimensions d ≥ 4. -/
example : ∃ ε : ℝ, 0 < ε ∧ ∀ d k : ℕ, 4 ≤ d → 1 ≤ k →
    ∀ {I : Type} [Fintype I] (A B : I → Matrix (Fin (2^k)) (word d 2) ℂ), ProductTP A B →
    ∀ δ : ℝ, (∀ M, M.PosSemidef → (1-M).PosSemidef →
      |(M * ((∑ i, act (A i) (B i) (copies d 2)) - bellProj (Fin (2^k)))).trace.re| ≤ δ) →
      ε ≤ δ := by
  obtain ⟨ε,hε,h⟩ := short_error
  exact ⟨ε,hε,fun d k hd hk => h d 2 k (by omega) le_rfl (by unfold shortTarget; omega)⟩

example : ∃ ε : ℝ, 0 < ε ∧ ∀ d k : ℕ, 4 ≤ d → 1 ≤ k →
    ∀ δ : ℝ, preparesClosure d 2 k δ → ε ≤ δ := by
  obtain ⟨ε,hε,h⟩ := short_closure
  exact ⟨ε,hε,fun d k hd hk => h d 2 k (by omega) le_rfl (by unfold shortTarget; omega)⟩

example : sparseBlock 3 2 1 0 ∧ ¬Grid.localBlock 0 := Grid.separation

/-- Removing the terminal condition recovers the entire class of finite LOCC runs. -/
example (S : Bi (Fin 2)) :
    Grid.Tree (fun _ _ => True) (H := word 3 2) 1 1 S ↔ Run (Fin 2) (copies 3 2) S :=
  Grid.unrestricted_iff

example (S : Bi (Fin 2)) (h : Grid.Tree (H := word 3 2)
    (fun A B => Grid.TwoColumns A ∨ Grid.TwoColumns B) 1 1 S) :
    ¬testClose S (bellProj (Fin 2)) 0 := Grid.no_two h

/-- Unrestricted continuations after the initial two instruments. -/
example {J I L : Type} [Fintype J] [DecidableEq J] [Fintype I] [Fintype L]
    (A : I → Matrix J (word 3 2) ℂ) (B : I → L → Matrix J (word 3 2) ℂ)
    (S : I → L → Bi (Fin 2)) (ha : Complete A) (hb : ∀ i, Complete (B i))
    (hs : ∀ i j, Run (Fin 2) (act (A i) (B i j) (copies 3 2)) (S i j))
    (he : testClose (∑ i, ∑ j, S i j) (bellProj (Fin 2)) 0)
    (i : I) (hi : A i ≠ 0) (b : Fin 3 → ℂ) (hne : b ≠ 0) :
    (Matrix.of (fun j x => ∑ s, A i j (s,x,()) * b s) : Matrix J (Fin 3) ℂ) ≠ 0 ∧
    (Matrix.of (fun j x => ∑ s, A i j (x,s,()) * b s) : Matrix J (Fin 3) ℂ) ≠ 0 :=
  ⟨Grid.first_full ha hb hs he i hi true b hne, Grid.first_full ha hb hs he i hi false b hne⟩

#print axioms E17.zero_row
#print axioms E17.bell_factor
#print axioms E17.Double.entry
#print axioms E17.Double.mixed_entry
#print axioms E17.Double.mixed_zero
#print axioms E17.Double.rank_two
#print axioms E17.Double.trace_bound
#print axioms E17.Double.cancel
#print axioms E17.Double.leaf
#print axioms E17.Double.compact_unit
#print axioms E17.Double.continuous_gain
#print axioms E17.Double.continuous_loss
#print axioms E17.Double.scale_bound
#print axioms E17.Double.budget
#print axioms E17.Double.gap
#print axioms E17.two_copy_error
#print axioms E17.two_copy_closure
#print axioms E17.two_copy_sep_iff
#print axioms E17.ProductTP.conj_right
#print axioms E17.SepScoreAt.negativity
#print axioms E17.short_error
#print axioms E17.short_sep_iff
#print axioms E17.short_closure
#print axioms E17.Grid.Plan.balance
#print axioms E17.Grid.Plan.equal
#print axioms E17.Grid.Plan.across
#print axioms E17.Grid.Plan.support
#print axioms E17.Grid.Plan.ratio
#print axioms E17.Grid.Plan.margin
#print axioms E17.Grid.Plan.cycle
#print axioms E17.Grid.Plan.strict_max
#print axioms E17.Grid.unique_six
#print axioms E17.Grid.Plan.six_of_full
#print axioms E17.Grid.Plan.full_minor
#print axioms E17.Grid.Plan.six_cases
#print axioms E17.Grid.Plan.seven_cases
#print axioms E17.Grid.Plan.seven_corners
#print axioms E17.Grid.congr_iff
#print axioms E17.Grid.impossible
#print axioms E17.Grid.leaf_classify
#print axioms E17.Grid.Matched.plan
#print axioms E17.Grid.partner_of_two
#print axioms E17.Grid.unrestricted_iff
#print axioms E17.Grid.initial_plan
#print axioms E17.Grid.thin_plan
#print axioms E17.Grid.two_plan
#print axioms E17.Grid.localBlock.to_prepares
#print axioms E17.Grid.localBlock.to_sparse
#print axioms E17.Grid.no_exact
#print axioms E17.Grid.no_thin
#print axioms E17.Grid.no_two
#print axioms E17.Grid.separation
#print axioms E17.Run.replay
#print axioms E17.Run.exact_of_support
#print axioms E17.Run.pure_bound
#print axioms E17.Run.supported_bound
#print axioms E17.Run.supported_bound_adjoint
#print axioms E17.pure_pair
#print axioms E17.Wedge.Viable.done
#print axioms E17.Wedge.Fit.left
#print axioms E17.Wedge.Fit.right
#print axioms E17.Wedge.Fit.gram
#print axioms E17.Grid.slice_leaf
#print axioms E17.Grid.Tree.fit
#print axioms E17.Grid.slices
#print axioms E17.Grid.first_full
#print axioms E17.Grid.missing_product
#print axioms E17.Grid.missing_other
#print axioms E17.Grid.Square.plan
#print axioms E17.Grid.plan_iff_of_square
#print axioms E17.Grid.rectangle_supported
#print axioms E17.orthogonal_hs2
#print axioms E17.orthogonal_bound
#print axioms E17.Grid.diagonal_balance
#print axioms E17.Grid.diagonal_square
#print axioms E17.common_commute
#print axioms E17.common_support
#print axioms E17.Run.common
#print axioms E17.Grid.Axes.unique
#print axioms E17.Grid.Plan.transport_regular
#print axioms E17.Grid.effect_frame
#print axioms E17.Grid.frame_balance
#print axioms E17.Grid.frame_square

example : ¬Grid.Assembly 1 1 ∧ ¬Grid.RegularPair 1 1 :=
  ⟨Grid.no_assembly,Grid.no_regular_root⟩

#print axioms E17.Grid.DiagonalPlan.align
#print axioms E17.Grid.DiagonalPlan.merge
#print axioms E17.Grid.RegularPair.add_left
#print axioms E17.Grid.RegularPair.add_right
#print axioms E17.Grid.no_regular_root
#print axioms E17.Grid.Assembly.diagonal
#print axioms E17.Grid.no_assembly
#print axioms E17.pure_tangent
#print axioms E17.Run.schmidt_line
#print axioms E17.Run.tangent
#print axioms E17.Run.tangent_zero
