module

public import LeanPlayground.E17.Gram.Step0Minus
public import LeanPlayground.E17.Gram.Step0Plus
public import LeanPlayground.E17.Gram.Step1Minus
public import LeanPlayground.E17.Gram.Step1Plus
public import LeanPlayground.E17.Gram.Step2Minus
public import LeanPlayground.E17.Gram.Step2Plus
public import LeanPlayground.E17.Gram.Step3Minus
public import LeanPlayground.E17.Gram.Step3Plus
public import LeanPlayground.E17.Gram.Step4Minus
public import LeanPlayground.E17.Gram.Step4Plus
public import LeanPlayground.E17.Gram.SwapMinus
public import LeanPlayground.E17.Gram.SwapPlus

/-!
# A fourth-moment endpoint with a swap component

Only the last two Gram certificates change. The integer endpoint has
weights 199980 on the identity and 20 on the swap, with scale 100000.
-/

@[expose] public noncomputable section
namespace E17.FourCert

/-- The permutation interchanging replicas zero and two. -/
def swap02 : QOp Qut := Matrix.of fun x y =>
  if x = (y.2.2.1, y.2.1, y.1, y.2.2.2) then 1 else 0

private theorem swap_endpoint : qScaled 100000 (fun x y =>
    199980 * iUnit x y + 20 * iUnit x (y.2.2.1, y.2.1, y.1, y.2.2.2)) =
    (2 : ℝ) • (((9999 : ℝ) / 10000) • (1 : QOp Qut) +
      ((1 : ℝ) / 10000) • swap02) := by
  ext x y
  by_cases h : x = y <;> by_cases e : x = (y.2.2.1, y.2.1, y.1, y.2.2.2) <;>
    norm_num [qScaled, castQ, iUnit, Matrix.one_apply, swap02, Complex.real_smul, h, e]

theorem chain_swap : FourLe (quadK eps)
    ((2 : ℝ) • (((9999 : ℝ) / 10000) • (1 : QOp Qut) +
      ((1 : ℝ) / 10000) • swap02)) := by
  have t0 := FourLe.checked 100000 s0 step0Minus step0Plus
  have t1 := FourLe.checked 100000 s1 step1Minus step1Plus
  have t2 := FourLe.checked 100000 s2 step2Minus step2Plus
  have t3 := FourLe.checked 100000 s3 step3Minus step3Plus
  have t4 := FourLe.checked 100000 s4 step4Minus step4Plus
  have t5 := FourLe.checked 100000 s5 swapMinus swapPlus
  have h := t0 |>.trans t1 |>.trans t2 |>.trans t3 |>.trans t4 |>.trans t5
  rw [g0, qScaled_start (by decide), cast_kernel, swap_endpoint] at h
  exact h

end E17.FourCert
