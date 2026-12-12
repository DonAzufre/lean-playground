module

public import LeanPlayground.E17.MomentRate
public import LeanPlayground.E17.Purity
public import LeanPlayground.E17.Resolvent

/-! A first improvement of the logarithmic-negativity bound for qutrit pairs. -/

@[expose] public noncomputable section
namespace E17
open Matrix

theorem second_estimate (n : ℕ) : CutEstimate 2 2 n := by
  apply estimate_of_pure (by norm_num) (by decide) fourth (purity n)
  intro J _ _ _ A
  obtain ⟨Q, hQ, hcost⟩ := cutoff A
  have he : hs2 (1 - Qᴴ) = hs2 (1 - Q) := by
    rw [← Matrix.conjTranspose_one (n := J) (α := ℂ), ← Matrix.conjTranspose_sub,
      hs2, Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
    simp [hs2]
  refine ⟨Qᴴ, he.le.trans hQ, fun B M => ?_⟩
  have h := cut_cs A B Qᴴ M
  rw [Matrix.conjTranspose_conjTranspose] at h
  apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans
  have hn : 0 ≤ fourth M := hs2_nonneg _
  linarith only [mul_le_mul_of_nonneg_right hcost
    (show 0 ≤ hs2 B ^ 2 * fourth M by positivity)]

theorem second_upper : D 3 ≤ (2 * Real.log 3 - Real.log 2) / (3 * Real.log 2) := by
  have h : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h' := moment_rate (p := 2) (by decide) (by norm_num) second_estimate
    (by push_cast; linarith)
  norm_num at h'
  exact h'

end E17
