module

public import LeanPlayground.E17.MergeProduct
public import LeanPlayground.E17.MergeBounds
public import LeanPlayground.E17.MergeScalar

/-!
# The optimal binary steering value is a qutrit lower bound

The operational compression theorem applies on the open interval (0, 1/2).
Reflection and separate endpoint evaluations suffice to cover all scalar
values, hence all block lengths. The numerical ceiling here concerns the
steering objective alone.
-/

@[expose] public noncomputable section
namespace E17.Merge
open Real

private theorem keep_qutrit {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    Estimate.keepProb 3 2 r = 1/2 + sqrt (r*(1-r)) := by
  have ht : 0 ≤ 1-r := sub_nonneg.mpr hr'
  norm_num [Estimate.keepProb]
  rw [sqrt_mul hr, ← mul_add, mul_pow, inv_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    add_sq, sq_sqrt hr, sq_sqrt ht]
  ring

private theorem half_rate {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    1/2 + sqrt (r*(1-r)) - Estimate.mergeCost 3 r ≤ LOCC 3 := by
  have base : 1/2 ≤ LOCC 3 := by
    rw [LOCC_eq (by decide : 2 ≤ 3)]
    exact distill_three.1
  rcases hr.eq_or_lt with h|h
  · subst r
    simpa [Estimate.mergeCost] using base
  rcases hr'.eq_or_lt with h'|h'
  · subst r
    have hs : sqrt ((1:ℝ)/2 * (1-1/2)) = 1/2 := by
      rw [show (1:ℝ) / 2 * (1-1/2) = (1/2)^2 by ring, sqrt_sq (by norm_num)]
    have hc : Estimate.mergeCost 3 (1/2) = 1 := by
      have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      rw [Estimate.mergeCost, show ((3 : ℕ) : ℝ)-2 = 1 by norm_num,
        show (1:ℝ)-1/2 = 1/2 by ring, show (1:ℝ)/(1/2) = 2 by norm_num,
        one_div, Real.log_inv, div_eq_iff hl.ne']
      ring
    rw [hs, hc]
    exact le_trans (by norm_num) base
  have ht := compression_transfer (d := 3) (k := 2) (by decide) (by decide) h
    (by norm_num; exact h')
  rw [LOCC_eq (by decide : 2 ≤ 2), distill_two, mul_one, keep_qutrit hr (by linarith)] at ht
  exact ht

private theorem scalar_nonempty : scalarRates.Nonempty :=
  ⟨_, 0, le_rfl, zero_le_one, rfl⟩

/-- Every block optimum gives a lower bound on the unrestricted qutrit rate. -/
theorem steering_le_LOCC (n : ℕ) (hn : 0 < n) : sSup (steeringRates n) ≤ LOCC 3 := by
  rw [steering_supremum n hn]
  apply csSup_le scalar_nonempty
  rintro _ ⟨r, hr, hr', rfl⟩
  rcases le_total r (1/2) with h|h
  · exact half_rate hr h
  have he := half_rate (sub_nonneg.mpr hr') (show 1-r ≤ 1/2 by linarith)
  have hc : Estimate.mergeCost 3 (1-r) = Estimate.mergeCost 3 r := by
    simp only [Estimate.mergeCost, sub_sub_cancel, show ((3 : ℕ) : ℝ)-2 = 1 by norm_num,
      one_div, Real.log_inv]
    ring
  rwa [hc, sub_sub_cancel, mul_comm (1-r) r] at he

/-- Numerical enclosure of the common block optimum. -/
theorem steering_bounds (n : ℕ) (hn : 0 < n) :
    0.5255045858 < sSup (steeringRates n) ∧ sSup (steeringRates n) ≤ 0.525504586 := by
  rw [steering_supremum n hn]
  constructor
  · have h := Estimate.qutrit_certificate
    rw [keep_qutrit (by norm_num) (by norm_num)] at h
    exact lt_of_lt_of_le (by norm_num) (h.trans
      (le_csSup scalarRates_bdd ⟨_, by norm_num, by norm_num, rfl⟩))
  · apply csSup_le scalar_nonempty
    rintro _ ⟨r, hr, hr', rfl⟩
    exact scalar_upper hr hr'

end E17.Merge
