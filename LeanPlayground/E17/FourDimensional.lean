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

The five comparisons end at (5039701/2500000)I. This yields the pure-state
factor 20000000/5039701 and the exponential rate threshold (10079402/2109375)^(1/4).
-/

@[expose] public noncomputable section
namespace E17
open Matrix

namespace DimFour

theorem chain : Le (kernel edgeMat) (((5039701:ℝ)/2500000) • (1 : COp Edge)) := by
  have t0 := Le.checked scale s0 step0Minus step0Plus
  have t1 := Le.checked scale s1 step1Minus step1Plus
  have t2 := Le.checked scale s2 step2Minus step2Plus
  have t3 := Le.checked scale s3 step3Minus step3Plus
  have t4 := Le.checked scale s4 step4Minus step4Plus
  have h := t0 |>.trans t1 |>.trans t2 |>.trans t3 |>.trans t4
  rw [g0, scaled_start (by decide), guard_kernel, cast_kernel, g5, scaled_end,
    show ((403176080 : ℕ) : ℝ) / (scale : ℝ) = 5039701/2500000 by norm_num [scale]] at h
  exact h

theorem purity (n : ℕ) (M : Matrix (word 4 n) (word 4 n) ℂ) (hm : supported (copies 4 n) M) :
    ((20000000:ℝ)/5039701)^n * sixth M ≤ (hs2 M)^3 := by
  rw [show (20000000:ℝ)/5039701 = 8/(5039701/2500000) by norm_num]
  exact purity_of_comparison (by norm_num) chain n M hm

end DimFour

theorem four_upper : LOCC 4 ≤ Real.log (10079402/2109375) / (4 * Real.log 2) := by
  have h := DimFour.upper (by norm_num : (2:ℝ) ≤ 5039701/2500000)
    (DimFour.purity_of_comparison (by norm_num) DimFour.chain)
  rwa [show (64:ℝ)*(5039701/2500000)/27 = 10079402/2109375 by norm_num] at h

theorem four_improves :
    Real.log (10079402/2109375) / (4 * Real.log 2) < Real.log (24/5) / (4 * Real.log 2) :=
  div_lt_div_of_pos_right (Real.log_lt_log (by norm_num) (by norm_num))
    (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

theorem four_below_log_negativity :
    Real.log (10079402/2109375) / (4 * Real.log 2) < Real.log (1 + 2/4) / Real.log 2 := by
  have h := Real.log_lt_log (by norm_num) (by norm_num : (10079402:ℝ)/2109375 < (1+2/4)^4)
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [Real.log_pow, Nat.cast_ofNat] at h
  rw [div_lt_div_iff₀ (by positivity) h2]
  linarith only [mul_lt_mul_of_pos_right h h2]

end E17
