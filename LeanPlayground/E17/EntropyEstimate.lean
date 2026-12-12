module

public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An elementary upper bound on a merging cost

The power-of-two condition evaluates the first logarithm exactly. An
upper estimate for the eighth root of the reciprocal remaining mass
then reduces the second logarithm to a rational inequality.
-/

@[expose] public noncomputable section
namespace E17.Estimate

def mergeCost (d : ℕ) (r : ℝ) : ℝ :=
  (r * Real.log (((d : ℝ) - 2) / r) - (1 - r) * Real.log (1 - r)) / Real.log 2

theorem entropy_upper {d w : ℕ} {r z : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (he : (d : ℝ) - 2 = 2 ^ w * r)
    (hz : 1 ≤ z) (hz' : 1 ≤ z ^ 8 * (1 - r)) :
    mergeCost d r ≤ r * w + (1 - r) * 8 * (z - 1) / (69314718 / 100000000) := by
  have hp := sub_pos.mpr hr1
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hrec : (1 - r)⁻¹ ≤ z ^ 8 := by
    rw [← one_div, div_le_iff₀ hp]
    exact hz'
  have hlog : -Real.log (1 - r) ≤ 8 * (z - 1) := by
    have hu := Real.log_le_log (inv_pos.mpr hp) hrec
    rw [Real.log_inv, Real.log_pow, Nat.cast_ofNat] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hz)) (by norm_num))
  have hden : (69314718 : ℝ) / 100000000 ≤ Real.log 2 :=
    le_trans (by norm_num) Real.log_two_gt_d9.le
  rw [mergeCost, he, mul_div_cancel_right₀ _ hr.ne', Real.log_pow, ← mul_assoc,
    sub_eq_add_neg (r * w * Real.log 2), ← mul_neg, add_div, mul_div_cancel_right₀ _ h₂.ne']
  apply add_le_add_right
  calc
    _ ≤ (1 - r) * (8 * (z - 1)) / Real.log 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hp.le) h₂.le
    _ = (1 - r) * 8 * (z - 1) / Real.log 2 := by rw [mul_assoc]
    _ ≤ _ := div_le_div_of_nonneg_left
      (mul_nonneg (mul_nonneg hp.le (by norm_num)) (sub_nonneg.mpr hz)) (by norm_num) hden

end E17.Estimate
