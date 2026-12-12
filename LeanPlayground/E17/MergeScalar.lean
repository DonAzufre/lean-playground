module

public import LeanPlayground.E17.EntropyEstimate

/-!
# An upper certificate for the qutrit compression objective

By symmetry it suffices to take `t = sqrt (r/(1-r))` between zero and one.
After clearing a positive denominator, tangents for the logarithms give
cubic lower bounds on the gap from the claimed ceiling. The small interval
uses a tangent near the maximizer, with the logarithms certified by the
first two terms of the inverse hyperbolic tangent series.
-/

@[expose] public noncomputable section
namespace E17.Merge

private def gap (t : ℝ) : ℝ :=
  0.025504586 * (1 + t^2) * Real.log 2 - t * Real.log 2 +
    (1 + t^2) * Real.log (1 + t^2) - 2*t^2 * Real.log t

private def cubic (x y u v t : ℝ) : ℝ :=
  0.025504586 * (1 + t^2) * 0.6931471803 - t * 0.6931471808 +
    ((1 + t^2) * (v + 1) - y) - 2*t^2 * (u + t/x - 1)

/-- Tangent at `x` for log and at `y` for the convex function z log z. -/
private theorem minorant {x y u v t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t)
    (hu : Real.log x ≤ u) (hv : v ≤ Real.log y) : cubic x y u v t ≤ gap t := by
  have h₁ : Real.log t ≤ u + t/x - 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos ht hx)
    rw [Real.log_div ht.ne' hx.ne'] at h
    linarith
  have h₂ : (1 + t^2) * (v + 1) - y ≤ (1 + t^2) * Real.log (1 + t^2) := by
    have ht' : 0 < 1 + t^2 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos hy ht')
    rw [Real.log_div hy.ne' ht'.ne'] at h
    have h' := mul_le_mul_of_nonneg_left (le_trans (sub_le_sub hv le_rfl) h) ht'.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ ht'.ne'] at h'
    linarith only [h']
  unfold cubic gap
  exact sub_le_sub (add_le_add (sub_le_sub
    (mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by positivity))
    (mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le ht.le)) h₂)
    (mul_le_mul_of_nonneg_left h₁ (by positivity))

private def a : ℝ := 0.06212353216

private theorem log_cert {x z : ℝ} (hz : 0 ≤ z) (hz' : z < 1)
    (h : x = (1 + z)/(1 - z)) : 2*(z + z^3/3) ≤ Real.log x := by
  have ht := Real.sum_range_le_log_div hz hz' 2
  rw [h]
  norm_num [Finset.sum_range_succ] at ht
  linarith only [ht]

private theorem log_a : Real.log a ≤ -2.7786304210078 := by
  have ha : 0 < a := by norm_num [a]
  have h := log_cert (x := (2^4*a)⁻¹) (z := (1-16*a)/(1+16*a))
    (by norm_num [a]) (by norm_num [a]) (by norm_num [a])
  rw [Real.log_inv, Real.log_mul (by positivity) ha.ne', Real.log_pow] at h
  norm_num [a] at h ⊢
  linarith only [h, Real.log_two_gt_d9]

private theorem log_b : 0.003851905127 ≤ Real.log (1 + a^2) := by
  exact le_trans (by norm_num [a]) (log_cert (z := a^2/(2+a^2))
    (by norm_num [a]) (by norm_num [a]) (by norm_num [a]))

private theorem lower_cubic {A B C D x y : ℝ} (hD : 0 ≤ D)
    (hA : 0 < A - D*(y+2*x))
    (hdisc : (B - D*(x^2+2*x*y))^2 ≤ 4 * (A - D*(y+2*x)) * (C - D*y*x^2))
    {t : ℝ} (ht : t ≤ y) : 0 ≤ C - B*t + A*t^2 - D*t^3 := by
  let U := A - D*(y+2*x)
  let V := B - D*(x^2+2*x*y)
  let W := C - D*y*x^2
  have hq : 0 ≤ W - V*t + U*t^2 := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 4*U by unfold U; positivity)
    change V^2 ≤ 4*U*W at hdisc
    linarith only [sq_nonneg (2*U*t - V), hdisc]
  have he : C - B*t + A*t^2 - D*t^3 =
      W - V*t + U*t^2 + D*(y-t)*(t-x)^2 := by unfold U V W; ring
  rw [he]
  exact add_nonneg hq (mul_nonneg (mul_nonneg hD (sub_nonneg.mpr ht)) (sq_nonneg _))

private theorem small {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/8) : 0 ≤ gap t := by
  apply le_trans _ (minorant (by norm_num [a] : 0 < a) (by positivity) ht log_a log_b)
  have h := lower_cubic (x := a) (D := 2/a)
    (A := 0.025504586 * 0.6931471803 + 3 + 0.003851905127 + 2 * 2.7786304210078)
    (B := 0.6931471808) (C := 0.025504586 * 0.6931471803 + 0.003851905127 - a^2)
    (by norm_num [a]) (by norm_num [a]) (by norm_num [a]) ht'
  unfold cubic
  convert h using 1
  ring

private theorem medium {t : ℝ} (ht : 1/8 ≤ t) (ht' : t ≤ 1/3) : 0 ≤ gap t := by
  have hl : Real.log (1/4) ≤ -1.38 := by
    rw [one_div, Real.log_inv, Real.log_four_eq]
    linarith only [Real.log_two_gt_d9]
  apply le_trans _ (minorant (by norm_num) (by norm_num) (by linarith : 0 < t)
    hl Real.log_one.ge)
  unfold cubic
  linarith only [ht, sq_nonneg (t-1/8), mul_nonneg (sub_nonneg.mpr ht') (sq_nonneg (t-1/8))]

private theorem large {t : ℝ} (ht : 1/3 ≤ t) (ht' : t ≤ 1) : 0 ≤ gap t := by
  apply le_trans _ (minorant (by norm_num) (by norm_num) (by linarith : 0 < t)
    Real.log_one.le Real.log_one.ge)
  have h : 0 ≤ t := by linarith
  unfold cubic
  linarith only [h, mul_nonneg h (sub_nonneg.mpr ht),
    mul_nonneg h (mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ht')), sq_nonneg t]


private theorem half {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    (1/2 + Real.sqrt (r*(1-r)) - 0.525504586) * Real.log 2 ≤
      -r * Real.log r - (1-r)*Real.log (1-r) := by
  rcases hr.eq_or_lt with hr | hr
  · subst r
    norm_num
    linarith only [Real.log_two_gt_d9]
  let t := Real.sqrt (r/(1-r))
  have hp : 0 < 1-r := by linarith
  have ht : 0 < t := by unfold t; positivity
  have htsq : t^2 = r/(1-r) := Real.sq_sqrt (by positivity)
  have ht1 : t ≤ 1 := by
    have hh : t^2 ≤ 1 := htsq.le.trans ((div_le_one hp).mpr (by linarith))
    nlinarith
  have hg : 0 ≤ gap t := by
    rcases le_total t (1/8) with h | h
    · exact small ht h
    rcases le_total t (1/3) with h' | h'
    · exact medium h h'
    exact large h' ht1
  have hs : Real.sqrt (r*(1-r)) = t * (1-r) := by
    rw [← Real.sqrt_sq (show 0 ≤ t * (1-r) by positivity), mul_pow, htsq]
    congr 1
    field_simp
  have hlog : Real.log r = 2 * Real.log t + Real.log (1-r) := by
    have h := congrArg Real.log htsq
    rw [Real.log_pow, Nat.cast_ofNat, Real.log_div hr.ne' hp.ne'] at h
    linarith only [h]
  rw [hs, hlog]
  unfold gap at hg
  rw [htsq, show 1 + r/(1-r) = (1-r)⁻¹ by field_simp; ring, Real.log_inv] at hg
  field_simp at hg
  linarith only [hg]

/-- Ceiling for the qutrit single-step objective, independent of achievability. -/
theorem scalar_upper {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    1/2 + Real.sqrt (r*(1-r)) - Estimate.mergeCost 3 r ≤ 0.525504586 := by
  rw [sub_le_comm, Estimate.mergeCost, le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)),
    show ((3 : ℕ) : ℝ) - 2 = 1 by norm_num, one_div r, Real.log_inv, mul_neg, ← neg_mul]
  rcases le_total r (1/2) with h | h
  · exact half hr h
  have h' := half (sub_nonneg.mpr hr') (show 1-r ≤ 1/2 by linarith)
  rw [sub_sub_cancel, mul_comm (1-r) r] at h'
  linarith only [h']

end E17.Merge
