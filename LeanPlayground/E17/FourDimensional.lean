module

public import LeanPlayground.E17.DimFourComparison
public import LeanPlayground.E17.DimFourGuard
public import LeanPlayground.E17.DimFourRate
public import LeanPlayground.E17.DimFour.Step0Minus
public import LeanPlayground.E17.DimFour.Step0Plus
public import LeanPlayground.E17.DimFour.Step1Minus
public import LeanPlayground.E17.DimFour.Step1Plus
public import LeanPlayground.E17.DimFour.Step2Minus
public import LeanPlayground.E17.DimFour.Step2Plus
public import LeanPlayground.E17.DimFour.Step3Minus
public import LeanPlayground.E17.DimFour.Step3Plus
public import LeanPlayground.E17.DimFour.Step4Minus
public import LeanPlayground.E17.DimFour.Step4Plus

/-!
# A third-moment upper bound at local dimension four

The five comparisons end at (252/125)I. This yields the pure-state
factor 250/63 and the exponential rate threshold (1792/375)^(1/4).
-/

@[expose] public noncomputable section
namespace E17
open Matrix

namespace DimFour

theorem chain : Le (kernel edgeMat) (((252:ℝ)/125) • (1 : COp Edge)) := by
  have t0 := Le.checked scale s0 step0Minus step0Plus
  have t1 := Le.checked scale s1 step1Minus step1Plus
  have t2 := Le.checked scale s2 step2Minus step2Plus
  have t3 := Le.checked scale s3 step3Minus step3Plus
  have t4 := Le.checked scale s4 step4Minus step4Plus
  have h := t0 |>.trans t1 |>.trans t2 |>.trans t3 |>.trans t4
  rw [g0, scaled_start (by decide), guard_kernel, cast_kernel, g5, scaled_end,
    show ((403200 : ℕ) : ℝ) / (scale : ℝ) = 252/125 by norm_num [scale]] at h
  exact h

theorem purity (n : ℕ) (M : Matrix (word 4 n) (word 4 n) ℂ) (hm : supported (copies 4 n) M) :
    ((250:ℝ)/63)^n * sixth M ≤ (hs2 M)^3 := by
  rw [show (250:ℝ)/63 = 8/(252/125) by norm_num]
  exact purity_of_comparison (by norm_num) chain n M hm

end DimFour

theorem four_upper : LOCC 4 ≤ Real.log (1792/375) / (4 * Real.log 2) := by
  have h := DimFour.upper (by norm_num : (2:ℝ) ≤ 252/125)
    (DimFour.purity_of_comparison (by norm_num) DimFour.chain)
  rwa [show (64:ℝ)*(252/125)/27 = 1792/375 by norm_num] at h

theorem four_below_log_negativity :
    Real.log (1792/375) / (4 * Real.log 2) < Real.log (1 + 2/4) / Real.log 2 := by
  have h := Real.log_lt_log (by norm_num) (by norm_num : (1792:ℝ)/375 < (1+2/4)^4)
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [Real.log_pow, Nat.cast_ofNat] at h
  rw [div_lt_div_iff₀ (by positivity) h2]
  linarith only [mul_lt_mul_of_pos_right h h2]

end E17
