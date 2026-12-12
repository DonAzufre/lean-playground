module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Size estimates at the quadratic height scale

With height proportional to `N²`, powers of the height and the number
of frequencies are eventually bounded by `2^H`. The resulting exponential
costs can be absorbed into the gap between the two small-value thresholds.
-/

@[expose] public section

namespace A36.HalfRank

open Filter Real

private theorem poly_le_two_pow (m : ℕ) :
    ∀ᶠ H : ℕ in atTop, H ^ m ≤ 2 ^ H := by
  filter_upwards [(isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) m
    (by norm_num : (1 : ℝ) < 2)).def zero_lt_one] with H h
  simp only [Real.norm_eq_abs, one_mul, abs_of_nonneg (show 0 ≤ (H : ℝ) ^ m by positivity),
    abs_of_nonneg (show 0 ≤ (2 : ℝ) ^ H by positivity)] at h
  exact_mod_cast h

/-- Choose a single exponential bound and a threshold for the scale `N`.
All six estimates then hold simultaneously. -/
theorem scales {d : ℕ} (hd : 4 ≤ d) (A M m D : ℕ) (hA : 1 ≤ A) (hM : 0 < M)
    (C : ℝ) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      let H := M * A * N ^ 2
      let V := (N : ℝ) ^ d * log N
      0 < H ∧ H ^ m ≤ 2 ^ H ∧ (A * N) ^ d ≤ 2 ^ H ∧ exp (-(1/2) * V) < 1 ∧
      2 * (2 : ℝ) ^ (2 * H) ≤ exp (K * (N : ℝ) ^ d) ∧
      2 * ((D : ℝ) * ((2 : ℝ) ^ (2 * H) * exp (-(2 * C) * V))) ≤ exp (-C * V) := by
  let K := 1 + 2 * (M : ℝ) * A
  refine ⟨K, by unfold K; positivity, ?_⟩
  have hheight (N : ℕ) : A * N ≤ M * A * N ^ 2 := by
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left A (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans
      (Nat.le_mul_of_pos_left _ hM)
  have hlim : Tendsto (fun N : ℕ => M * A * N ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun N => (Nat.le_mul_of_pos_left N hA).trans (hheight N)) tendsto_id
  filter_upwards [hlim.eventually (poly_le_two_pow m), hlim.eventually (poly_le_two_pow d),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (((D : ℝ) + K) / C),
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (1 : ℝ)] with N hm hd' hlog hN
  have hn : 1 < N := by exact_mod_cast hN
  have hNd : 1 ≤ (N : ℝ) ^ d := one_le_pow₀ hN.le
  have hlog' : 0 < log (N : ℝ) := log_pos hN
  let H := M * A * N ^ 2
  let V := (N : ℝ) ^ d * log N
  have hV : 0 < V := by unfold V; positivity
  have hcost : 2 * (2 : ℝ) ^ (2 * H) ≤ exp (K * (N : ℝ) ^ d) := by
    have htwo : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
    refine (mul_le_mul htwo (pow_le_pow_left₀ (by positivity) htwo (2 * H))
      (by positivity) (exp_pos _).le).trans ?_
    rw [← exp_nat_mul, ← exp_add, exp_le_exp]
    unfold H K
    push_cast
    have hp : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ d := pow_le_pow_right₀ hN.le (by omega)
    linarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * (M : ℝ) * A by positivity)]
  refine ⟨by positivity, hm, (Nat.pow_le_pow_left (hheight N) d).trans hd',
    exp_lt_one_iff.mpr (by exact mul_neg_of_neg_of_pos (by norm_num) hV), hcost, ?_⟩
  have hDV : (D : ℝ) + K * (N : ℝ) ^ d ≤ C * V := by
    have hl : (D : ℝ) + K ≤ log N * C := (div_le_iff₀ hC).mp hlog
    unfold V
    linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ (N : ℝ) ^ d by positivity),
      mul_le_mul_of_nonneg_left hNd (Nat.cast_nonneg (α := ℝ) D)]
  have hD : (D : ℝ) ≤ exp D := by linarith [add_one_le_exp (D : ℝ)]
  calc
    _ = (D : ℝ) * (2 * (2 : ℝ) ^ (2 * H)) * exp (-(2 * C) * V) := by ring
    _ ≤ exp D * exp (K * (N : ℝ) ^ d) * exp (-(2 * C) * V) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hD hcost (by positivity) (exp_pos _).le)
        (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add, ← exp_add, exp_le_exp]
      linarith

end A36.HalfRank
