module

public import LeanPlayground.A36.Spectrum
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Integer relations on a valuation level

On the support of a leading vector, every phase has the same valuation
greater than one. Every integral linear dependence among the corresponding
eigenvalues therefore has coefficient sum zero.
-/

@[expose] public section

namespace A36

open Finset

variable {n : ℕ} [NeZero n]

/-- A linear relation among eigenvalues gives a monomial relation among phases. -/
theorem phase_relation (s : ℝ) (d : ZMod n → ℤ)
    (he : ∑ j, (d j : ℝ) * eigenvalue j = 0) :
    ∏ j, phase s j ^ d j = 1 := by
  have h (j : ZMod n) :
      phase s j ^ d j = Complex.exp (↑(s * ((d j : ℝ) * eigenvalue j)) * Complex.I) := by
    rw [phase, ← Complex.exp_int_mul]
    simp only [Complex.ofReal_mul, Complex.ofReal_intCast]
    congr 1
    ring
  simp_rw [h]
  rw [← Complex.exp_sum, ← sum_mul, ← Complex.ofReal_sum, ← mul_sum,
    he, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

/-- The nonzero coordinates of a leading vector lie on a common affine
hyperplane over the rationals. -/
theorem face {K : Type*} [Zero K] (s : ℝ) (V : ValuationSubring ℂ)
    (f : ZMod n → K) (b : ZMod n)
    (hf : ∀ j, f j ≠ 0 ↔ V.valuation (phase s j) = V.valuation (phase s b))
    (hM : 1 < V.valuation (phase s b)) (d : ZMod n → ℤ)
    (hd : ∀ j, f j = 0 → d j = 0) (he : ∑ j, (d j : ℝ) * eigenvalue j = 0) :
    ∑ j, d j = 0 := by
  have hprod (S : Finset (ZMod n)) :
      V.valuation (phase s b) ^ (∑ j ∈ S, d j) = V.valuation (∏ j ∈ S, phase s j ^ d j) := by
    induction S using Finset.induction_on with
    | empty => rw [sum_empty, prod_empty, zpow_zero, map_one]
    | @insert j S hj ih =>
      rw [sum_insert hj, prod_insert hj, zpow_add₀ (zero_lt_one.trans hM).ne', ih,
        map_mul, map_zpow₀]
      by_cases h : f j = 0
      · rw [hd j h, zpow_zero, zpow_zero]
      · rw [(hf j).mp h]
  apply (zpow_eq_one_iff_right₀ zero_le hM.ne').mp
  rw [hprod, phase_relation s d he, map_one]

end A36
