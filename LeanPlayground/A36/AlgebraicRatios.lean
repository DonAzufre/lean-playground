module

public import LeanPlayground.A36.OddGaps
public import LeanPlayground.A36.Transcendence
public import Diaz.Mirror.gelfond_schneider

/-! # Algebraic phase ratios on odd cycles

For three distinct eigenvalues the ratio of the two gaps is algebraic
and irrational. Gelfond–Schneider applies to the actual elapsed angle,
including when that angle is a nonzero multiple of a full turn.
-/

@[expose] public section

namespace A36

variable {n : ℕ} [NeZero n]

private theorem algebraic_eigenvalue (j : ZMod n) :
    IsAlgebraic ℚ (eigenvalue j : ℂ) := by
  have h (k : ZMod n) : IsIntegral ℚ (character k) := by
    apply IsIntegral.of_pow (NeZero.pos n)
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
    exact isIntegral_one
  rw [eigenvalue_eq]
  exact ((h j).add (h (-j))).isAlgebraic

/-- At nonzero time, at most one of the two ratios sharing a base phase
can be algebraic if the three eigenvalues are distinct. -/
theorem not_both_algebraic_of_odd (hn : Odd n) {t : ℝ} (ht : t ≠ 0) {a b c : ZMod n}
    (hab : eigenvalue a ≠ eigenvalue b) (hac : eigenvalue a ≠ eigenvalue c)
    (hbc : eigenvalue b ≠ eigenvalue c) :
    ¬ (IsAlgebraic ℚ (phase t a / phase t b) ∧ IsAlgebraic ℚ (phase t a / phase t c)) := by
  rintro ⟨hb, hc⟩
  let r := (eigenvalue a - eigenvalue c) / (eigenvalue a - eigenvalue b)
  let l : ℂ := ↑(t * (eigenvalue a - eigenvalue b)) * Complex.I
  have hr : IsAlgebraic ℚ (r : ℂ) := by
    unfold r
    rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_sub, div_eq_mul_inv]
    exact ((algebraic_eigenvalue a).sub (algebraic_eigenvalue c)).mul
      (IsAlgebraic.inv_iff.mpr ((algebraic_eigenvalue a).sub (algebraic_eigenvalue b)))
  have hirr (q : ℚ) : (r : ℂ) ≠ (q : ℂ) := by
    rw [← Complex.ofReal_ratCast, Ne, Complex.ofReal_inj]
    exact (irrational_gap_ratio_of_odd hn hab hac hbc).ne_rat q
  have hl : l ≠ 0 := mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (mul_ne_zero ht (sub_ne_zero.mpr hab))) Complex.I_ne_zero
  have gap (j : ZMod n) : phase t a / phase t j =
      Complex.exp (↑(t * (eigenvalue a - eigenvalue j)) * Complex.I) := by
    rw [phase, phase, ← Complex.exp_sub, ← sub_mul, ← Complex.ofReal_sub, mul_sub]
  rw [gap] at hb hc
  apply GelfondSchneider.gelfond_schneider r l hr hirr hb hl
  unfold l
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_left_comm r t, show
    r * (eigenvalue a - eigenvalue b) = eigenvalue a - eigenvalue c from
      div_mul_cancel₀ _ (sub_ne_zero.mpr hab)]
  exact hc

end A36
