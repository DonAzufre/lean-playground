module

public import LeanPlayground.E17.SteerDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The qutrit block has a positive excess yield

The two independent signs per site have coefficients √2 and −1.
Their squared coefficients sum to three, exactly the number of auxiliary
coordinates at that site. This gives normalization. The correlation with
the first sign determines the expected number of hits.
-/

@[expose] public noncomputable section
namespace E17.Weak

variable {n : ℕ}

theorem prob3_nonneg (z : Draw n) : 0 ≤ prob3 z := by
  unfold prob3
  positivity

private abbrev Bits (n : ℕ) := (Fin n ⊕ Fin n) → Bool

private def record (z : Draw n) : Bits n
  | .inl i => z.2 i
  | .inr i => (z.1 i).2

private def splitDraw (n : ℕ) : Draw n ≃ Bits n × (Fin n → Fin 3) where
  toFun z := (record z, fun i => (z.1 i).1)
  invFun w := (fun i => (w.2 i, w.1 (.inr i)), fun i => w.1 (.inl i))
  left_inv _ := rfl
  right_inv w := by
    refine Prod.ext ?_ rfl
    funext i
    cases i <;> rfl

private def coef : (Fin n ⊕ Fin n) → ℝ
  | .inl _ => Real.sqrt 2
  | .inr _ => -1

private def coeffSum (w : Bits n) : ℝ :=
  a0 + a (Fin n × Fin 3) * ∑ i, sgn (w i) * coef i

private theorem tilt_eq (z : Draw n) : tilt z.1 z.2 = coeffSum (record z) := by
  simp only [tilt, coeffSum, Fintype.sum_sum_type, record, coef, mul_neg_one,
    Finset.sum_neg_distrib, Finset.sum_add_distrib, sub_eq_add_neg, mul_comm (Real.sqrt 2)]

private theorem coeff_norm (n : ℕ) :
    (∑ j : Fin n ⊕ Fin n, (coef j)^2) = (Fintype.card (Fin n × Fin 3) : ℝ) := by
  simp only [Fintype.sum_sum_type, coef, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

private theorem sum_prob3_mul (f : Bits n → ℝ) :
    (∑ z : Draw n, prob3 z * f (record z)) =
      avg (fun w : Bits n => coeffSum w ^ 2 * f w) := by
  let F (w : Bits n × (Fin n → Fin 3)) :=
    ((4:ℝ)^n)⁻¹ * (1/3:ℝ)^n * coeffSum w.1 ^ 2 * f w.1
  have eq (z : Draw n) : prob3 z * f (record z) = F (splitDraw n z) := by
    unfold prob3
    rw [tilt_eq z]
    rfl
  rw [Fintype.sum_equiv (splitDraw n) _ F eq, Fintype.sum_prod_type]
  have hc : (Fintype.card (Bits n) : ℝ) = (4:ℝ)^n := by
    simp only [Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_sum, Fintype.card_fin]
    push_cast
    rw [pow_add, ← mul_pow]
    norm_num
  unfold avg F
  rw [hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
    Fintype.card_fin]
  push_cast
  rw [one_div, inv_pow]
  field_simp

theorem prob3_mass (n : ℕ) [NeZero n] : ∑ z : Draw n, prob3 z = 1 := by
  have h := sum_prob3_mul (n := n) (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  unfold coeffSum
  rw [avg_affine_sq, coeff_norm, a_norm]

private theorem prob3_sign (i : Fin n) :
    (∑ z : Draw n, prob3 z * sgn (z.2 i)) =
      2 * a0 * a (Fin n × Fin 3) * Real.sqrt 2 := by
  rw [show (∑ z : Draw n, prob3 z * sgn (z.2 i)) =
    avg (fun w : Bits n => coeffSum w ^ 2 * sgn (w (.inl i))) from
      sum_prob3_mul (n := n) (fun w => sgn (w (.inl i)))]
  exact avg_affine_sq_sign a0 (a (Fin n × Fin 3)) coef (.inl i)

private theorem prob3_hit (i : Fin n) :
    (∑ z : Draw n, prob3 z * (if z.2 i then (0 : ℝ) else 1)) =
      1 / 2 + a0 * a (Fin n × Fin 3) * Real.sqrt 2 := by
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_le i.val |>.trans_lt i.isLt)⟩
  have eq (z : Draw n) : prob3 z * (if z.2 i then (0 : ℝ) else 1) =
      prob3 z * (1/2) + prob3 z * sgn (z.2 i) * (1/2) := by
    cases z.2 i <;> norm_num [sgn]
    ring
  simp only [eq, Finset.sum_add_distrib, ← Finset.sum_mul, prob3_sign, prob3_mass]
  ring

private theorem gain_sqrt (n : ℕ) :
    (n : ℝ) * (a0 * a (Fin n × Fin 3) * Real.sqrt 2) = Real.sqrt (n / 6 : ℝ) := by
  have h : 0 ≤ (n : ℝ) * (a0 * a (Fin n × Fin 3) * Real.sqrt 2) := by
    unfold a0 a
    positivity
  rw [← Real.sqrt_sq h]
  congr 1
  simp only [mul_pow, a0_sq, a_sq, Fintype.card_prod, Fintype.card_fin,
    Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  push_cast
  by_cases hn : (n : ℝ) = 0
  · simp [hn]
  field_simp
  ring

theorem prob3_mean (n : ℕ) :
    (∑ z : Draw n, prob3 z * (yield3 z : ℝ)) = n / 2 + Real.sqrt (n / 6 : ℝ) := by
  simp only [yield3, hits, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [prob3_hit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← gain_sqrt]
  ring

theorem prob3_gain :
    (2760 : ℝ) < ∑ z : Draw 5461, prob3 z * (yield3 z : ℝ) := by
  rw [prob3_mean]
  have h : (30 : ℝ) < Real.sqrt (5461/6) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  push_cast
  linarith

end E17.Weak
