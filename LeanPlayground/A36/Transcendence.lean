module

public import LeanPlayground.A36.Fourier
public import LeanPlayground.A36.Obstruction
public import Mathlib.NumberTheory.Niven

/-! # The transcendence input needed to close the spectral argument

The proof of the classical theorem is imported only in the final module.
This keeps the algebraic and Fourier arguments independently checkable.
-/

@[expose] public section

namespace A36

open scoped Real

/-- Gelfond–Schneider in its logarithmic form, including nonzero logs of one. -/
def LogarithmTheorem : Prop :=
  ∀ b l : ℂ, IsAlgebraic ℚ b → (∀ q : ℚ, b ≠ (q : ℂ)) →
    IsAlgebraic ℚ (Complex.exp l) → l ≠ 0 → Transcendental ℚ (Complex.exp (b * l))

/-- Two algebraic phases already exclude every nonzero time for these lengths. -/
theorem time_eq_zero_of_algebraic (gs : LogarithmTheorem) {n : ℕ} [NeZero n]
    (hn : n = 5 ∨ 7 ≤ n) (t : ℝ)
    (h0 : IsAlgebraic ℚ (phase t (0 : ZMod n)))
    (h1 : IsAlgebraic ℚ (phase t (1 : ZMod n))) : t = 0 := by
  by_contra ht
  let q : ℚ := 2 / (n : ℚ)
  let b : ℂ := ↑(Real.cos ((q : ℝ) * π))
  let l : ℂ := (↑t * 2) * Complex.I
  have hb : IsAlgebraic ℚ b := by
    have hh : IsAlgebraic ℤ b := by
      unfold b
      rw [Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_ratCast]
      exact Complex.isAlgebraic_cos_rat_mul_pi q
    exact hh.extendScalars (Int.cast_injective (α := ℚ))
  have hirr : ∀ r : ℚ, b ≠ (r : ℂ) := by
    intro r he
    apply (irrational_cos_rat_mul_pi (denominator_two_gt_three hn)).ne_rat r
    apply Complex.ofReal_injective
    rw [Complex.ofReal_ratCast]
    exact he
  have hl : l ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) two_ne_zero) Complex.I_ne_zero
  have hphase0 : phase t (0 : ZMod n) = Complex.exp l := by simp [phase, eigenvalue, l]
  have hphase1 : phase t (1 : ZMod n) = Complex.exp (b * l) := by
    have hn1 : 1 < n := by omega
    have hangle : 2 * π * ((1 : ZMod n).val : ℝ) / n = (q : ℝ) * π := by
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn1]
      unfold q
      push_cast
      ring
    unfold phase eigenvalue
    rw [hangle, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    unfold b l
    congr 1
    ring
  rw [hphase0] at h0
  rw [hphase1] at h1
  exact gs b l hb hirr h0 hl h1

/-- The correlation at displacement one is `n` at time zero. -/
theorem not_uniform_zero {n : ℕ} [NeZero n] (hn : 1 < n) :
    ¬ Uniform (phase (n := n) 0) := by
  intro hu
  have hne : (1 : ZMod n) ≠ 0 := by
    simpa only [Nat.cast_one] using
      (mt (ZMod.natCast_eq_zero_iff 1 n).mp (Nat.not_dvd_of_pos_of_lt Nat.one_pos hn))
  have h := (uniform_iff (norm_phase 0)).mp hu 1 hne
  simp [correlation, phase, ZMod.card, NeZero.ne n] at h

end A36
