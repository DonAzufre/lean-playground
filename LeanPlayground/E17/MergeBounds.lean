module

public import LeanPlayground.E17.MergeGap
public import LeanPlayground.E17.MergeNumerics

/-! # Unassisted lower bounds from conditional compression -/

@[expose] public noncomputable section
namespace E17

theorem merged_lower : 0.5255045858 < LOCC 3 ∧ 1.0838687468 < L :=
  Estimate.optimized Merge.transition

theorem merged_lower_all {d : ℕ} (hd : 3 ≤ d) :
    1.0510091716 / ((d : ℝ)-1) < LOCC d := by
  have hd' : 3 ≤ (d : ℝ) := by exact_mod_cast hd
  rw [div_lt_iff₀ (by linarith : 0 < (d : ℝ)-1), mul_comm, LOCC_eq (by omega : 2 ≤ d)]
  have h := merged_lower.1
  rw [LOCC_eq (by decide : 2 ≤ 3)] at h
  refine lt_of_lt_of_le ?_ (distill_monotone (by decide : 2 ≤ 3) (by omega : 2 ≤ d) hd)
  norm_num
  linarith

theorem merged_four : 0.3546815935 < LOCC 4 :=
  Estimate.level_four Merge.transition

theorem merged_from_four {d : ℕ} (hd : 4 ≤ d) :
    1.0640447805 / ((d : ℝ)-1) < LOCC d := by
  have hd' : 4 ≤ (d : ℝ) := by exact_mod_cast hd
  rw [div_lt_iff₀ (by linarith : 0 < (d : ℝ)-1), mul_comm, LOCC_eq (by omega : 2 ≤ d)]
  have h := merged_four
  rw [LOCC_eq (by decide : 2 ≤ 4)] at h
  refine lt_of_lt_of_le ?_ (distill_monotone (by decide : 2 ≤ 4) (by omega : 2 ≤ d) hd)
  norm_num
  linarith

/-- The rate inequality expressed directly in terms of fixed-length outputs. -/
theorem compression_transfer {d k : ℕ} (hk : 2 ≤ k) (hd : k < d)
    {r : ℝ} (hr : 0 < r) (hr' : r < ((d:ℝ)-2)/(d-1)) :
    Estimate.keepProb d k r * LOCC k - Estimate.mergeCost d r ≤ LOCC d := by
  rw [LOCC_eq hk, LOCC_eq (hk.trans hd.le)]
  exact Merge.transition d k hk hd r hr hr'

end E17
