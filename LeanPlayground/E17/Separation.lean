module

public import LeanPlayground.E17.MergeOptimum
public import LeanPlayground.E17.SparseRate
public import LeanPlayground.E17.StrongConverse

/-!
# Scope of the qutrit bounds

The binary steering objective is below the LOCC rate, which is bounded by
the rate of complete product Kraus families. Uniformly in the steering block
length, the two outer quantities differ by more than 0.0594 ebit per input.
This comparison leaves the position of the LOCC rate within the interval open.
-/

@[expose] public noncomputable section
namespace E17
open Filter

/-- Pass from inclusion for finite, fixed-output protocols to their suprema. -/
theorem LOCC_le_sep : LOCC 3 ≤ fixedRate sepBlock := by
  apply csSup_le_csSup sep_bounded ⟨0, Set.mem_insert _ _⟩
  apply Set.insert_subset_insert
  rintro r ⟨hr, h⟩
  refine ⟨hr, fun δ hδ => ?_⟩
  filter_upwards [h δ hδ] with n hn
  exact hn.sep

/-- A converse valid for all separable operations cannot match the binary
steering value, even after optimizing this objective over every block length. -/
theorem steering_sep_gap (n : ℕ) (hn : 0 < n) :
    sSup (Merge.steeringRates n) + 0.0594 < Real.log (3/2)/Real.log 2 ∧
      Real.log (3/2)/Real.log 2 ≤ fixedRate sepBlock := by
  refine ⟨?_, sep_lower⟩
  have h := Real.log_lt_log (by norm_num : (0:ℝ) < 2^31)
    (by norm_num : (2:ℝ)^31 < (3/2)^53)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hl : (31:ℝ)/53 < Real.log (3/2)/Real.log 2 := by
    rw [lt_div_iff₀ h₂]
    linarith
  exact lt_trans (by linarith only [(Merge.steering_bounds n hn).2]) hl

end E17
