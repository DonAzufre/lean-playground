module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Numerical estimates for a prescribed number of sweeps

Work in logarithms to avoid normalizing integers with billions of bits.
All constants are rational and the logarithm estimates use explicit
remainders or one-sided inequalities.
-/
@[expose] public noncomputable section
namespace E17.Refine
open Real

def saving : ℝ := 0.99999999952

theorem sweep_count :
    ((3:ℝ)^((2^10:ℕ)+1))^3 * (1-1/4000:ℝ)^(2^24:ℕ) ≤ 1 := by
  have h₁ : log 3 < 1.2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/2)
    rw [log_div (by norm_num) (by norm_num)] at h
    linarith only [h, log_two_lt_d9]
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1-1/4000)
  have hp : 0 < (1-1/4000:ℝ) := by norm_num
  rw [← log_le_log_iff (by positivity) zero_lt_one, log_one,
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow]
  push_cast
  linarith only [h₁, h₂]

theorem aggregate_cost :
    ((((2^10:ℕ):ℝ)+2)^6+1) * (17/18:ℝ)^((2^10:ℕ)+1) ≤
      saving ^ ((2^10:ℕ) * (2 * 2^24)) := by
  apply le_trans (b := (2:ℝ)⁻¹ ^ 24)
  · rw [show (2^10:ℕ)+1 = 25*41 by decide, pow_mul (17/18:ℝ)]
    apply le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by norm_num : (17/18:ℝ)^25 ≤ 0.24) 41) (by positivity))
    norm_num
  have hs : 0 < saving := by norm_num [saving]
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [log_inv] at hl
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_inv, log_pow]
  push_cast
  unfold saving at hl
  unfold saving
  linarith only [log_two_gt_d9, hl]

private theorem log_two_floor : 0.69314718055994 ≤ log 2 := by
  have h := sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num) 15
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

private theorem log_ratio : log (3/2) ≤ 0.40546510810817 := by
  have h := (abs_le.mp (sum_range_sub_log_div_le (by norm_num : |(1:ℝ)/5| < 1) 11)).2
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

theorem rate_decimal {a : ℝ} (ha : 0 < a) (he : a^5 * 8 = saving * 3^4) :
    log a / log 2 < 0.667970000439 := by
  have hs : 0 < saving := by norm_num [saving]
  have hl := congrArg log he
  rw [log_mul (by positivity) (by norm_num), log_mul hs.ne' (by norm_num),
    show (8:ℝ) = 2^3 by norm_num, log_pow, log_pow, log_pow] at hl
  have hr := log_ratio
  rw [log_div (by norm_num) (by norm_num)] at hr
  push_cast at hl
  rw [div_lt_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
  have h := log_le_sub_one_of_pos hs
  unfold saving at hl h
  linarith only [hl, h, hr, log_two_floor]

/-- Even a rounded decimal upper bound improves the previous explicit threshold. -/
theorem decimal_improves : 0.667970000439 < log (81/8) / (5 * log 2) := by
  have hl : 0.40546510810816 ≤ log (3/2) := by
    have h := sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 1/5) (by norm_num) 11
    norm_num [Finset.sum_range_succ] at h
    linarith only [h]
  have hu : log 2 ≤ 0.69314718055996 := by
    have h := (abs_le.mp (sum_range_sub_log_div_le (by norm_num : |(1:ℝ)/3| < 1) 15)).2
    norm_num [Finset.sum_range_succ] at h
    linarith only [h]
  have hp := log_pos (by norm_num : (1:ℝ)<2)
  rw [lt_div_iff₀ (by positivity), show (81:ℝ)/8 = (3/2)^4 * 2 by norm_num,
    log_mul (by norm_num) (by norm_num), log_pow, Nat.cast_ofNat]
  linarith only [hl,hu]

end E17.Refine
