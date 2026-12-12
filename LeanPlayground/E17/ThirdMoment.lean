module

public import LeanPlayground.E17.CubeLocal
public import LeanPlayground.E17.CubePartial
public import LeanPlayground.E17.CubePower
public import LeanPlayground.E17.CubeTest
public import LeanPlayground.E17.CubeSupport
public import LeanPlayground.E17.CubeTrace
public import LeanPlayground.E17.SixthCut
public import LeanPlayground.E17.MomentRate
public import LeanPlayground.E17.DistanceRate

/-!
# A third-moment converse for two-way qutrit distillation

The three-replica test tensorises even for inputs correlated across copies.
We insert its bound into the compression estimate and the two-trace argument.
-/

@[expose] public noncomputable section
namespace E17

/-- The third reduced moment of any vector in the support. The vector need
not be a tensor product or have unit norm. -/
theorem third_purity (n : ℕ) (M : Matrix (word 3 n) (word 3 n) ℂ)
    (h : supported (copies 3 n) M) :
    (4:ℝ)^n * sixth M ≤ (hs2 M)^3 := by
  obtain ⟨P, hP, _, _, hT⟩ := cube_power cube_local cube_partial n
  obtain ⟨v, hv, he⟩ := cube_support n M h
  rw [he, hv, cube_trace]
  refine (mul_le_mul_of_nonneg_left (cube_test (basis3 n) v P _ hP hT)
    (by positivity : (0:ℝ) ≤ 4^n)).trans_eq ?_
  rw [← mul_assoc, ← mul_pow, mul_pow _ (sqLen v), ← pow_mul, mul_comm n 3, pow_mul]
  norm_num

theorem third_estimate (n : ℕ) : CutEstimate 3 4 n := by
  apply estimate_of_pure (by norm_num) (by decide) sixth (third_purity n)
  intro J _ _ _ A
  exact sixth_cut A

theorem third_upper : D 3 ≤ Real.log (27/4) / (4 * Real.log 2) := by
  have he : Real.log (27/4) = 3 * Real.log 3 - Real.log 4 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (27:ℝ) = 3^3 by norm_num,
      Real.log_pow, Nat.cast_ofNat]
  have h := moment_rate (p := 3) (by decide) (by norm_num) third_estimate
    (by push_cast; rw [← he]; exact Real.log_nonneg (by norm_num))
  rw [he]
  norm_num at h
  exact h

/-- Strict comparison with the logarithmic-negativity bound. -/
theorem third_strict : Real.log (27/4) / (4 * Real.log 2) < Real.log (5/3) / Real.log 2 := by
  have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hx := Real.log_lt_log (by norm_num : (0:ℝ) < 27/4)
    (by norm_num : (27:ℝ)/4 < (5/3)^4)
  rw [Real.log_pow, Nat.cast_ofNat] at hx
  rw [div_lt_div_iff₀ (by positivity) h]
  linarith only [mul_lt_mul_of_pos_right hx h]

/-- In the fixed-length, vanishing operational distance formulation. -/
theorem qutrit_bounds :
    1 / 2 ≤ LOCC 3 ∧ LOCC 3 ≤ Real.log (27/4) / (4 * Real.log 2) ∧
    Real.log (27/4) / (4 * Real.log 2) < Real.log (5/3) / Real.log 2 := by
  rw [LOCC_eq (by decide : 2 ≤ 3)]
  exact ⟨distill_three.1, third_upper, third_strict⟩

end E17
