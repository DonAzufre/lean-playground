module

public import LeanPlayground.A36.ThreePrime.Slices

/-!
# Simultaneous Fourier witnesses at the two ends

Normalize the vector at its largest valuation and the reciprocal vector
at its own largest valuation. At every frequency their unnormalized
transforms multiply to n, a unit at the chosen valuation. Thus the two
reduced transforms have disjoint supports, also within each slice.
-/

@[expose] public section

namespace A36.ThreePrime

open Finset IsLocalRing

variable {n : ℕ} [NeZero n]

theorem two_ends (V : ValuationSubring ℂ) [CharZero (ResidueField V)]
    (s : ℝ) (hu : Uniform (phase (n := n) s)) (a b : ZMod n)
    (ha : ∀ j : ZMod n, V.valuation (phase s a) ≤ V.valuation (phase s j))
    (hb : ∀ j : ZMod n, V.valuation (phase s j) ≤ V.valuation (phase s b))
    (hlt : V.valuation (phase s a) < V.valuation (phase s b)) :
    ∃ f g : ZMod n → ResidueField V,
      (∀ j, f (-j) = f j) ∧ weight f = weight (reducedDFT V f) ∧
      (∀ j, f j ≠ 0 ↔ V.valuation (phase s j) = V.valuation (phase s b)) ∧
      (∀ j, g (-j) = g j) ∧ weight g = weight (reducedDFT V g) ∧
      (∀ j, g j ≠ 0 ↔ V.valuation (phase s j) = V.valuation (phase s a)) ∧
      ∀ j, reducedDFT V f j ≠ 0 → reducedDFT V g j ≠ 0 → False := by
  have hinv : phase (n := n) (-s) = fun j => (phase s j)⁻¹ := by
    funext j
    simp [phase, neg_mul, Complex.exp_neg]
  have hv (j : ZMod n) := V.valuation.pos_iff.mpr (phase_ne_zero s j)
  have hu' : Uniform (phase (n := n) (-s)) := by
    rw [hinv]
    exact uniform_inv _ (norm_phase s) hu
  have ha' (j : ZMod n) : V.valuation (phase (-s) j) ≤ V.valuation (phase (-s) a) := by
    rw [hinv, Valuation.map_inv, Valuation.map_inv]
    exact (inv_le_inv₀ (hv _) (hv _)).mpr (ha j)
  obtain ⟨f, hsf, hwf, hf, hF⟩ := top_reduction V s hu b hb
  obtain ⟨g, hsg, hwg, hg, hG⟩ := top_reduction V (-s) hu' a ha'
  refine ⟨f, g, hsf, hwf, hf, hsg, hwg, ?_, ?_⟩
  · intro j
    rw [hg, hinv, Valuation.map_inv, Valuation.map_inv, inv_inj]
  intro j hfj hgj
  have hn : V.valuation (n : ℂ) = 1 := by
    have hunit : IsUnit (n : V) := by
      rw [← residue_ne_zero_iff_isUnit, map_natCast]
      exact Nat.cast_ne_zero.mpr (NeZero.ne n)
    rw [← map_natCast V.subtype n]
    exact (V.valuation_eq_one_iff _).mp hunit
  have h := transform_mul_inverse (norm_phase s) hu j
  rw [← hinv, transform_even (phase_neg (-s))] at h
  have he := congrArg V.valuation h
  rw [map_mul, hF j hfj, hG j hgj, hn, hinv, Valuation.map_inv,
    ← div_eq_mul_inv, div_eq_one_iff_eq (hv a).ne'] at he
  exact hlt.ne he.symm

omit [NeZero n] in
/-- Joint bound on a pair of Fourier supports, restricted to any list of indices. -/
theorem slice_capacity {K ι : Type} [Zero K] [Fintype ι]
    (F G : ZMod n → K) (hd : ∀ j, F j ≠ 0 → G j ≠ 0 → False) (e : ι → ZMod n) :
    weight (fun i => F (e i)) + weight (fun i => G (e i)) ≤ Fintype.card ι := by
  classical
  have hh : Disjoint (univ.filter fun i => F (e i) ≠ 0) (univ.filter fun i => G (e i) ≠ 0) :=
    disjoint_left.mpr fun i hi hj => hd _ (mem_filter.mp hi).2 (mem_filter.mp hj).2
  rw [weight, weight, ← card_union_of_disjoint hh]
  exact card_le_univ _

end A36.ThreePrime
