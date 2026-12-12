module

public import LeanPlayground.E17.MergeTransition

/-!
# A quantitative gap to the limiting rate

Put m = d − 1. Compressing from dimension 2m + 1 to m + 1 makes the
unperturbed acceptance probability exactly one half. With amplitude
t = 1 / (20 m (1 + log m)), the gain in the scaled output exceeds
the communication cost by more than 2t/3.
-/

@[expose] public noncomputable section
namespace E17
open Estimate

private theorem log_ratio {m a t : ℝ} (hm : 1 ≤ m) (ha : a = 1 + Real.log m)
    (ht : t = 1 / (20 * m * a)) :
    Real.log ((2*m-1) / t^2) ≤ 7 + 5 * Real.log m := by
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  have ha0 : 0 < a := by linarith [Real.log_nonneg hm]
  have ham : a ≤ m := by linarith [Real.log_le_sub_one_of_pos hm0]
  have hu : (2*m-1) / t^2 ≤ 2^10 * m^5 := by
    rw [ht, one_div_pow, one_div, div_inv_eq_mul]
    calc
      _ ≤ 2*m * (20*m*m)^2 :=
        mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left ham (by positivity)) 2) (sq_nonneg _) (by positivity)
      _ = 800 * m^5 := by ring
      _ ≤ 2^10 * m^5 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have h := Real.log_le_log (div_pos (by linarith) (by rw [ht]; positivity)) hu
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_lt_d9]

private theorem entropy_tail {r : ℝ} (hr : r < 1) :
    -(1-r) * Real.log (1-r) ≤ r := by
  have h := sub_pos.mpr hr
  have hu := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at hu
  have hv := mul_le_mul_of_nonneg_left hu h.le
  rw [mul_sub, mul_inv_cancel₀ h.ne'] at hv
  linarith

private theorem cost_bound {m a t : ℝ} (hm : 1 ≤ m) (ha : a = 1 + Real.log m)
    (ht : t = 1 / (20 * m * a)) (ht1 : t^2 < 1) :
    (t^2 * Real.log ((2*m-1)/t^2) - (1-t^2) * Real.log (1-t^2)) / Real.log 2 ≤
      12 * a * t^2 := by
  have ha1 : 1 ≤ a := by linarith [Real.log_nonneg hm]
  have hlog : Real.log ((2*m-1) / t^2) + 1 ≤ 12 * a * Real.log 2 := by
    have h : (2:ℝ)/3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith only [log_ratio hm ha ht, ha, ha1,
      mul_le_mul_of_nonneg_left h (zero_le_one.trans ha1)]
  rw [div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  linarith only [entropy_tail ht1, mul_le_mul_of_nonneg_left hlog (sq_nonneg t)]

private theorem accept_bound {t : ℝ} (ht : t^2 ≤ 1 / 400) :
    1/2 + (19/20)*t ≤
      (Real.sqrt (1/2 * (1-t^2)) + Real.sqrt ((1-1/2) * t^2))^2 := by
  have ha : 0 ≤ 1/2 * (1-t^2) := by linarith
  have hb : 0 ≤ (1-1/2) * t^2 := by linarith [sq_nonneg t]
  have h : (19/40)*t ≤ Real.sqrt (1/2 * (1-t^2)) * Real.sqrt ((1-1/2) * t^2) := by
    rw [← Real.sqrt_mul ha]
    apply Real.le_sqrt_of_sq_le
    linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg t), sq_nonneg t]
  linarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, h]

private theorem net_gain {m a t p c u : ℝ} (hm : 1 ≤ m) (ha : 1 ≤ a)
    (ht : t = 1 / (20 * m * a)) (hp : 1/2 + (19/20)*t ≤ p)
    (hc : c ≤ 12 * a * t^2) (hu : 1 / m ≤ u) :
    m * u + 1 / (30 * m * a) < (2*m) * (p * u - c) := by
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have ht0 : 0 < t := by rw [ht]; positivity
  have hu1 : 1 ≤ m * u := by rwa [div_le_iff₀ hm0, mul_comm] at hu
  have hu0 : 0 ≤ u := (by positivity : 0 ≤ 1 / m).trans hu
  have e₁ : 2 * m * (12 * a * t^2) = 6/5 * t := by
    rw [ht]
    field_simp
    ring
  have e₂ : 1 / (30 * m * a) = 2/3 * t := by
    rw [ht]
    field_simp
    ring
  have h := mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_right hp hu0) hc) (show 0 ≤ 2*m by positivity)
  linarith only [h, e₁, e₂, ht0, mul_le_mul_of_nonneg_left hu1 ht0.le]

/-- Doubling the shifted dimension increases the scaled rate by an explicit amount. -/
theorem doubling_gain {d : ℕ} (hd : 2 ≤ d) :
    ((d:ℝ)-1) * D d + 1 / (30 * ((d:ℝ)-1) * (1 + Real.log ((d:ℝ)-1))) <
      (((2*d-1:ℕ):ℝ)-1) * D (2*d-1) := by
  let m := (d:ℝ) - 1
  let a := 1 + Real.log m
  let t := 1 / (20 * m * a)
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have hm : 1 ≤ m := by unfold m; linarith
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  have ha : 1 ≤ a := le_add_of_nonneg_right (Real.log_nonneg hm)
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/20 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    linarith only [one_le_mul_of_one_le_of_one_le hm ha]
  have ht2 : t^2 ≤ 1/400 :=
    (pow_le_pow_left₀ ht.le ht' 2).trans_eq (by norm_num)
  have e₁ : ((2*d-1:ℕ):ℝ)-1 = 2*m := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    unfold m
    ring
  have e₂ : ((2*d-1:ℕ):ℝ)-2 = 2*m-1 := by linarith only [e₁]
  have hr : t^2 < (((2*d-1:ℕ):ℝ)-2) / (((2*d-1:ℕ):ℝ)-1) := by
    rw [e₁, e₂]
    refine lt_of_lt_of_le (by linarith : t^2 < 1/2) ?_
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hp : 1/2 + (19/20)*t ≤ keepProb (2*d-1) d (t^2) := by
    have e : m / (2*m) = 1/2 := by field_simp
    unfold keepProb
    rw [e₁]
    simpa only [m, e] using accept_bound ht2
  have hc : mergeCost (2*d-1) (t^2) ≤ 12 * a * t^2 := by
    rw [mergeCost, e₂]
    exact cost_bound hm rfl rfl (by linarith)
  have h := Merge.transition (2*d-1) d hd (by omega) (t^2) (by positivity) hr
  rw [e₁]
  exact (net_gain hm ha rfl hp hc (distill_lower hd)).trans_le
    (mul_le_mul_of_nonneg_left h (by positivity))

/-- A lower bound on the separation from the limiting operational rate. -/
theorem quantitative_gap {d : ℕ} (hd : 2 ≤ d) :
    ((d:ℝ)-1) * LOCC d + 1 / (30 * ((d:ℝ)-1) * (1 + Real.log ((d:ℝ)-1))) < L := by
  rw [LOCC_eq hd]
  exact (doubling_gain hd).trans_le (scaled_le_limit (by omega))

end E17
