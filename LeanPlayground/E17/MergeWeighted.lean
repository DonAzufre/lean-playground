module

public import LeanPlayground.E17.MergeScalar

/-!
# A quadratic bound for a weighted steering gain

For a large bias, reducing its coefficient from one to q loses enough
to apply the scalar bound with a factor q². For a small bias the
entropy itself dominates a quadratic in the bias.
-/

@[expose] public noncomputable section
namespace E17.Merge
open Real

private theorem small_bias {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2)
    (hs : x*(1-x) ≤ (2*0.025504586)^2) :
    9.9 * (x*(1-x)) ≤ Estimate.mergeCost 3 x := by
  have h₁ : 0 < 1-x := by linarith
  have h₂ : 0 < log 2 := Real.log_pos (by norm_num)
  have hsmall : x ≤ 0.00262 := by
    by_contra! h
    have hp := mul_nonneg (sub_nonneg.mpr h.le)
      (show 0 ≤ 1-x-0.00262 by linarith)
    linarith only [hs, hp]
  have hlog : 8.5 * log 2 ≤ -log x := by
    have hp : x^2 * 2^17 ≤ 1 := by
      exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le hsmall 2)
        (by norm_num : (0 : ℝ) ≤ 2^17)) (by norm_num)
    have h := Real.log_le_log (by positivity) hp
    rw [log_mul (by positivity) (by norm_num), log_pow, log_pow, log_one] at h
    norm_num at h
    linarith only [h]
  have hterm : 1.4 * log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  rw [Estimate.mergeCost, show ((3:ℕ):ℝ)-2 = 1 by norm_num, one_div, Real.log_inv,
    le_div_iff₀ h₂]
  linarith only [mul_le_mul_of_nonneg_left hlog hx.le, mul_nonneg (sq_nonneg x) h₂.le,
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h₁) h₁.le,
    mul_le_mul_of_nonneg_left hterm (mul_nonneg hx.le h₁.le)]

/-- The improvement over the unweighted baseline scales at most quadratically
in the coefficient of the square-root term. -/
theorem weighted_upper {r q : ℝ} (hr : 0 < r) (hr' : r < 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    q * Real.sqrt (r*(1-r)) - Estimate.mergeCost 3 r ≤ 0.025504586 * q^2 := by
  let s := sqrt (r*(1-r))
  change q * s - Estimate.mergeCost 3 r ≤ _
  rcases le_total (2 * 0.025504586) s with h|h
  · have hgap : 0 ≤ s - 0.025504586 * (1+q) := by linarith only [h, hq']
    have h₀ : 1/2 + s - Estimate.mergeCost 3 r ≤ 0.525504586 :=
      scalar_upper hr.le hr'.le
    linarith only [h₀, mul_nonneg (sub_nonneg.mpr hq') hgap]
  have hs : s^2 = r*(1-r) := Real.sq_sqrt (mul_nonneg hr.le (sub_nonneg.mpr hr'.le))
  have hs' : r*(1-r) ≤ (2*0.025504586)^2 := by
    rw [← hs]
    exact pow_le_pow_left₀ (sqrt_nonneg _) h 2
  have he : 9.9 * s^2 ≤ Estimate.mergeCost 3 r := by
    rw [hs]
    rcases le_total r (1/2) with hhalf|hhalf
    · exact small_bias hr hhalf hs'
    have hsym : Estimate.mergeCost 3 (1-r) = Estimate.mergeCost 3 r := by
      simp only [Estimate.mergeCost, sub_sub_cancel, show ((3 : ℕ) : ℝ)-2 = 1 by norm_num,
        one_div, Real.log_inv]
      ring
    have ht := small_bias (sub_pos.mpr hr') (show 1-r ≤ 1/2 by linarith)
      (by rwa [sub_sub_cancel, mul_comm (1-r) r])
    rwa [hsym, sub_sub_cancel, mul_comm (1-r) r] at ht
  linarith only [he, sq_nonneg (q - 19.8*s), mul_nonneg hq hq]

end E17.Merge
