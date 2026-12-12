module

public import LeanPlayground.A36.AlgebraicRatios
public import LeanPlayground.A36.Complements

/-! # Separating prescribed spectral positions on odd cycles

At a putative mixing time one can separate the first index of any
spectrally distinct triple from at least one of the other two. Both
sides have exact complementary Fourier supports. Equal-length lists
entirely on opposite sides cannot have the same eigenvalue sum.
The final obstruction involves no time parameter or valuations.
-/

@[expose] public section

namespace A36

open Finset ThreePrime

variable {n : ℕ} [NeZero n]

/-- A cut separates the two marked indices. The Fourier transform preserves
the two sizes and complementarity. The last test allows repeated indices. -/
def SpectralSplit (a b : ZMod n) : Prop :=
  ∃ f g : ZMod n → ℂ, f a = 0 ∧ f b ≠ 0 ∧
    (∀ j, f (-j) = f j) ∧ (∀ j, g (-j) = g j) ∧
    weight f = weight (transform f) ∧ weight g = weight (transform g) ∧
    (∀ j, g j ≠ 0 ↔ f j = 0) ∧ (∀ j, transform g j ≠ 0 ↔ transform f j = 0) ∧
    ∀ (m : ℕ) [NeZero m] (r s : Fin m → ZMod n),
      (∀ i, f (r i) = 0) → (∀ i, f (s i) ≠ 0) →
        (∑ i, eigenvalue (r i)) ≠ ∑ i, eigenvalue (s i)

theorem split_of_transcendental_ratio {a b : ZMod n} {t : ℝ}
    (hu : Uniform (phase (n := n) t))
    (h : Transcendental ℚ (phase t a / phase t b)) : SpectralSplit a b := by
  obtain ⟨V, hc, hlt⟩ := Balance.specializeZero h
  rw [Valuation.map_div, div_lt_one₀ (V.valuation.pos_iff.mpr (phase_ne_zero t b))] at hlt
  obtain ⟨f, g, fs, gs, fw, gw, hf, hg, hG⟩ :=
    complementary_cut V _ (norm_phase t) (phase_neg t) hu _ ⟨b, hlt⟩
  refine ⟨f, g, Classical.byContradiction (fun h => (lt_irrefl _) ((hf a).mp h)),
    (hf b).mpr hlt, fs, gs, fw, gw, hg, hG, ?_⟩
  intro m _ r s hr hs he
  have hp : ∏ i, phase t (r i) = ∏ i, phase t (s i) := by
    simp only [phase, ← Complex.exp_sum, ← sum_mul, ← Complex.ofReal_sum, ← mul_sum, he]
  have hlt' (i) : V.valuation (phase t (r i)) < V.valuation (phase t (s i)) :=
    lt_of_le_of_lt (le_of_not_gt fun hi => (hf _).mpr hi (hr i)) ((hf _).mp (hs i))
  have hprod := prod_lt_prod_of_nonempty₀ (s := univ)
    (fun i _ => V.valuation.pos_iff.mpr (phase_ne_zero t (r i)))
    (fun i _ => hlt' i) univ_nonempty
  rw [← map_prod, ← map_prod, hp] at hprod
  exact (lt_irrefl _ hprod)

/-- The base index can be specified arbitrarily. The two other indices
need only give three distinct eigenvalues together with the base. -/
theorem split_of_uniform (hn : Odd n) {t : ℝ} (ht : t ≠ 0)
    (hu : Uniform (phase (n := n) t)) {a b c : ZMod n}
    (hab : eigenvalue a ≠ eigenvalue b) (hac : eigenvalue a ≠ eigenvalue c)
    (hbc : eigenvalue b ≠ eigenvalue c) : SpectralSplit a b ∨ SpectralSplit a c := by
  by_cases h : IsAlgebraic ℚ (phase t a / phase t b)
  · exact .inr (split_of_transcendental_ratio hu fun h' =>
      not_both_algebraic_of_odd hn ht hab hac hbc ⟨h, h'⟩)
  · exact .inl (split_of_transcendental_ratio hu h)

end A36
