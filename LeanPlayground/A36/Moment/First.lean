module

public import LeanPlayground.A36.Moment.Kernel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounding the first reflected trace by Parseval -/

@[expose] public section

namespace A36.Moment

open Finset Flags ThreePrime

/-- Doubling is injective in odd order, so Parseval bounds the sum of
squares at the reflected frequencies by the full Fourier energy. -/
theorem first_bound {n : ℕ} [NeZero n] (ho : Odd n) (S T : Finset (ZMod n))
    (hst : S.card = T.card) : first S T ≤ Real.sqrt n * (S.card : ℝ) := by
  let v : EuclideanSpace ℂ (ZMod n) := WithLp.toLp 2 fun y => if y ∈ T then 1 else 0
  have hv : ‖v‖^2 = (T.card : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [v, apply_ite]
  have he : ∑ x ∈ S, ‖transform v (2*x)‖^2 ≤ (n : ℝ) * S.card := by
    rw [hst, ← hv, ← parseval,
      ← sum_image (s := S) (f := fun x => ‖transform v x‖^2) (double_injective ho).injOn]
    exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  refine le_trans (b := ∑ x ∈ S, ‖transform v (2*x)‖) (sum_le_sum ?_) ?_
  · intro x _
    have h : transform v (2*x) = ∑ y ∈ T, character (y*(2*x)) := by
      simp [v, transform, ite_mul, mul_comm (2*x)]
    rw [h, coeff]
    exact Complex.re_le_norm _
  apply le_of_sq_le_sq _ (by positivity)
  have hc := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun x => ‖transform v (2*x)‖)
  simp only [one_pow, one_mul, sum_const, nsmul_eq_mul, mul_one] at hc
  refine hc.trans ((mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans ?_)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact le_of_eq (by ring)

end A36.Moment
