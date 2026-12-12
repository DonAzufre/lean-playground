module

public import LeanPlayground.E17.FourDimensional
public import LeanPlayground.E17.ProductTensor

/-!
# Bell-test probability in dimension four

Take the cutoff at the moment threshold, irrespective of the requested
number of Bell pairs. Tensoring the entire separable operation with itself
removes the resulting constant factor.
-/
@[expose] public noncomputable section
namespace E17

theorem four_budget {n k : ℕ} {s a : ℝ} (ha : 0 < a) (ha' : a^4 = 10079402/2109375)
    (h : TwoTraces (copies 4 n) k s) : s ≤ 4 * a^n := by
  have he : (16:ℝ)^4 * (((4:ℕ):ℝ)^n)^3 = (16*a^n)^4 * ((67500000:ℝ)/5039701)^n := by
    rw [mul_pow, mul_assoc, ← pow_mul a, mul_comm n 4, pow_mul a, ha', ← mul_pow,
      ← pow_mul, mul_comm n 3, pow_mul]
    norm_num
  rw [show 4 * a^n = 16 * a^n / 4 by ring]
  refine budget_at_size (by decide : 2 ≤ 4) (by decide : 0 < 3)
    (by norm_num : (0:ℝ) < 67500000/5039701) (by positivity) he.le ?_ h
  intro J fin dec ne A _
  rw [show (67500000:ℝ)/5039701 = (20000000/5039701)*(pairRank 4 / ((4:ℕ):ℝ))^3 by norm_num [pairRank]]
  exact estimate_at_size (by decide : 2 ≤ 4) (by positivity) (by decide : 0 < 3)
    sixth (DimFour.purity n) A (sixth_cut_at A (by positivity))

theorem four_sep_score {n k : ℕ} {s : ℝ} (h : SepScoreAt 4 n k s) :
    s ≤ (Real.exp (Real.log (10079402/2109375) / 4))^n := by
  have he : Real.exp (Real.log (10079402/2109375) / 4) ^ 4 = 10079402/2109375 := by
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0),
      Real.exp_log (by norm_num)]
  exact h.bound_of_budget (by decide) (Real.exp_pos _) (by norm_num : (1:ℝ) ≤ 4)
    (four_budget (Real.exp_pos _) he)

/-- The bound applies to arbitrary finite communication trees and output lengths. -/
theorem Run.four_bell_bound {n k : ℕ} {S : Bi (Out k)} (h : Run (Out k) (copies 4 n) S) :
    (bellProj (Out k) * S).trace.re ≤
      Real.exp ((n:ℝ) * (Real.log (10079402/2109375)/4) - k * Real.log 2) := by
  rw [bell_test, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  simp only [Out, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (four_sep_score h.toSepScoreAt) (by positivity)

end E17
