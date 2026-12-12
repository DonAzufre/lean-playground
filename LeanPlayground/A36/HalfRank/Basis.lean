module

public import LeanPlayground.A36.Tangent.Rank

/-!
# Choosing a transcendence basis among the phases

A basis of the finite phase set in the algebraic matroid consists of
phases themselves. The tangent bound controls its size. Algebraicity
over their generated field then extends from the other phases to every
element of the phase field.
-/

@[expose] public section

namespace A36.HalfRank

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem generated_algebraic {S B : Set ℂ}
    (h : ∀ x ∈ S, IsAlgebraic (Algebra.adjoin ℚ B) x)
    (z : ℂ) (hz : z ∈ IntermediateField.adjoin ℚ S) :
    IsAlgebraic (IntermediateField.adjoin ℚ B) z := by
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx =>
    exact (h x hx).extendScalars
      (Subalgebra.inclusion_injective (IntermediateField.algebra_adjoin_le_adjoin ℚ B))
  | algebraMap q => exact isAlgebraic_ratCast _ q
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ _ _ h₁ h₂ => exact h₁.mul h₂
  | inv _ _ h₁ => exact h₁.inv

/-- At exact mixing on an odd cycle, a basis of fewer than a quarter
of the phases suffices to make the entire phase field algebraic. -/
theorem phase_basis {n : ℕ} [NeZero n] (hn : Odd n) (hs : 1 < n) (t : ℝ)
    (hu : Uniform (phase (n := n) t)) :
    ∃ (r : ℕ) (θ : Fin r → ℂ), 4 * r < n ∧ AlgebraicIndependent ℚ θ ∧
      (∀ i, θ i ∈ Set.range (phase (n := n) t)) ∧
      ∀ z ∈ IntermediateField.adjoin ℚ (Set.range (phase (n := n) t)),
        IsAlgebraic (IntermediateField.adjoin ℚ (Set.range θ)) z := by
  classical
  let S := Set.range (phase (n := n) t)
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid ℚ ℂ).exists_isBasis S
  obtain ⟨hi, hsub, ha⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hB
  have hb : AlgebraicIndependent ℚ ((↑) : B → ℂ) := hi
  let : Fintype B := ((Set.finite_range (phase (n := n) t)).subset hsub).fintype
  let e := (Fintype.equivFin B).symm
  let θ : Fin (Fintype.card B) → ℂ := fun i => e i
  have he : Set.range θ = B := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).property
    · intro hz
      obtain ⟨i, hi⟩ := e.surjective ⟨z, hz⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  refine ⟨Fintype.card B, θ, ?_, hb.comp e e.injective, fun i => hsub (e i).property, ?_⟩
  · choose s hphase using fun i : B => hsub i.property
    apply Tangent.rank_bound hn hs t hu s
    exact (show (fun i => phase t (s i)) = ((↑) : B → ℂ) from funext hphase).symm ▸ hb
  · rw [he]
    exact generated_algebraic ha

end A36.HalfRank
