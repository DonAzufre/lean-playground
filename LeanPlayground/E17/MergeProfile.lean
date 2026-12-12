module

public import LeanPlayground.E17.MergeWeighted
public import LeanPlayground.E17.MergeChain

/-!
# Comparison functions for arbitrary sequences of compression steps

Put p = (k-1)/(d-1). At an input rate u in [0,1], the net gain above
p u is at most 4·0.025504586·p(1-p)u². A reciprocal affine function
of d-1 dominates this recurrence. These are estimates for the transfer
formula, with no upper bound on the operational LOCC rate implied.
-/

@[expose] public noncomputable section
namespace E17.Estimate

private theorem gain {p u r : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hr : 0 < r) (hr' : r < 1) :
    (Real.sqrt (p*(1-r)) + Real.sqrt ((1-p)*r))^2 * u - mergeCost 3 r ≤
      p*u + (1-2*p)*u*r + 0.102018344*p*(1-p)*u^2 := by
  have hs : 0 ≤ 1-p := sub_nonneg.mpr hp'
  have ht : 0 ≤ 1-r := sub_nonneg.mpr hr'.le
  have hq : Real.sqrt (p*(1-p)) ≤ 1/2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num, by nlinarith [sq_nonneg (p-1/2)]⟩
  have hw := Merge.weighted_upper hr hr'
    (by positivity : 0 ≤ 2 * Real.sqrt (p*(1-p)) * u)
    (by nlinarith [mul_le_mul_of_nonneg_right hq hu])
  have he : Real.sqrt (p*(1-r)) * Real.sqrt ((1-p)*r) =
      Real.sqrt (p*(1-p)) * Real.sqrt (r*(1-r)) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  rw [add_sq, mul_assoc 2, he, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hw
  linarith only [hw]

private theorem cost_extra {d k : ℕ} (hk : 2 ≤ k) (hd : k < d)
    {u r : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hr : 0 < r) :
    mergeCost 3 r + (1-2*(((k:ℝ)-1)/(d-1)))*u*r ≤ mergeCost d r := by
  rcases (show d = 3 ∨ 4 ≤ d by omega) with h|h
  · have he : k = 2 := by omega
    subst d k
    norm_num
  have hd' : 4 ≤ (d:ℝ) := by exact_mod_cast h
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have hp : 0 ≤ ((k:ℝ)-1)/(d-1) := div_nonneg (by linarith) (by linarith)
  have hm : (1-2*(((k:ℝ)-1)/(d-1)))*u ≤ 1 := by nlinarith
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : (2:ℝ) ≤ d-2)
  unfold mergeCost
  rw [show ((3:ℕ):ℝ)-2 = 1 by norm_num, one_div, Real.log_inv,
    Real.log_div (by linarith : (d:ℝ)-2 ≠ 0) hr.ne', div_add', div_le_div_iff_of_pos_right hl]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hr.le) hl.le,
    mul_le_mul_of_nonneg_left he hr.le]
  exact hl.ne'

private theorem reciprocal {a b t m : ℝ} (ha : 0 < a) (hb : 0.102018344 ≤ b)
    (ht : 0 < t) (hm : t < m) :
    t/m * (1/(a*t+b)) + 0.102018344 * (t/m) * (1-t/m) * (1/(a*t+b))^2 ≤
      1 / (a*m+b) := by
  have hb' : 0 < b := by linarith
  have hm' : 0 < m := ht.trans hm
  have haux : 0.102018344 * t * (a*m+b) ≤ b * m * (a*t+b) := by
    have ht' : t*(a*m+b) ≤ m*(a*t+b) := by nlinarith
    calc
      _ ≤ b * (t*(a*m+b)) := by rw [← mul_assoc]; gcongr
      _ ≤ b * (m*(a*t+b)) := by gcongr
      _ = _ := by ring
  field_simp
  linarith only [mul_le_mul_of_nonneg_left haux (sub_nonneg.mpr hm.le)]

/-- Every member of this family is preserved by every compression transfer. -/
theorem profile_step {a b : ℝ} (ha : 0 < a) (hb : 0.102018344 ≤ b) (hab : 1 ≤ a+b)
    {d k : ℕ} (hk : 2 ≤ k) (hd : k < d) {r : ℝ} (hr : 0 < r)
    (hr' : r < ((d:ℝ)-2)/(d-1)) :
    keepProb d k r * (1 / (a * ((k:ℝ)-1) + b)) - mergeCost d r ≤
      1 / (a * ((d:ℝ)-1) + b) := by
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have hd' : (k:ℝ) < d := by exact_mod_cast hd
  have ht : 0 < (k:ℝ)-1 := by linarith
  have hm : 0 < (d:ℝ)-1 := by linarith
  have hu : 1 ≤ a * ((k:ℝ)-1) + b := by nlinarith
  have h₀ : 0 ≤ 1/(a*((k:ℝ)-1)+b) := by positivity
  have h₁ := (div_le_one (zero_lt_one.trans_le hu)).mpr hu
  have h₂ := gain (div_nonneg ht.le hm.le) ((div_le_one hm).mpr (by linarith))
    h₀ h₁ hr (hr'.trans ((div_lt_one hm).mpr (by linarith)))
  apply le_trans _ (reciprocal ha hb ht (by linarith : (k:ℝ)-1 < d-1))
  simp only [keepProb]
  linarith only [h₂, cost_extra hk hd h₀ h₁ hr]

/-- An explicit dimension-dependent ceiling on every finite chain. -/
theorem Derives.ceiling {d : ℕ} {v : ℝ} (p : Derives d v) :
    v ≤ 1 / (0.897981656 * ((d:ℝ)-1) + 0.102018344) := by
  induction p with
  | base => norm_num
  | @step d k r u v _ hk hd hr hr' hv ih =>
    exact hv.trans ((sub_le_sub (mul_le_mul_of_nonneg_left ih (sq_nonneg _)) le_rfl).trans
      (profile_step (by norm_num) le_rfl (by norm_num) hk hd hr hr'))

end E17.Estimate
