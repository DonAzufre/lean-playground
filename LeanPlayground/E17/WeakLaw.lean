module

public import LeanPlayground.E17.WeakDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mean yield of one weak measurement block

The sign outcomes need not be independent after reweighting by the squared
amplitude. Only their individual first moments enter the count. The two
winnable sectors each have probability one third before the measurement.
-/

@[expose] public noncomputable section
namespace E17.Weak

variable {n : ℕ}

theorem weight_nonneg (z : Outcome n) : 0 ≤ weight z := by
  unfold weight
  positivity

private theorem sum_weight_mul (f : Outcome n → ℝ) :
    (∑ z : Outcome n, weight z * f z) =
      avg (fun e : Fin n → Fin 3 =>
        avg (fun g => amp g (fun i => sign (e i)) ^ 2 * f (g,e))) := by
  rw [Fintype.sum_prod_type_right]
  unfold avg
  have hc : (Fintype.card (Fin n → Fin 3) : ℝ)⁻¹ = (1/3 : ℝ)^n := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rw [one_div, inv_pow]
  rw [hc]
  simp only [Finset.mul_sum, weight]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro g _
  ring

private theorem sign_sq (x : Fin 3) : sign x * sign x = 1 := by
  unfold sign
  split <;> norm_num

theorem weight_mass (n : ℕ) [NeZero n] : ∑ z : Outcome n, weight z = 1 := by
  have h := sum_weight_mul (n := n) (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  simp only [avg_amp_sq _ (fun _ => sign_sq _), avg_const]

private theorem avg_entry {I : Type} [Fintype I] [DecidableEq I]
    (i : I) (f : Fin 3 → ℝ) :
    avg (fun e : I → Fin 3 => f (e i)) = (f 0 + f 1 + f 2) / 3 := by
  let J := {j : I // j ≠ i} → Fin 3
  let e : (I → Fin 3) ≃ Fin 3 × J := Equiv.piSplitAt i (fun _ => Fin 3)
  have hn : (Fintype.card J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have h := e.sum_comp (fun a => f a.1)
  unfold avg
  change (Fintype.card (I → Fin 3) : ℝ)⁻¹ * (∑ w, f (e w).1) = _
  rw [h, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fin.sum_univ_three]
  push_cast
  field_simp

private theorem win_indicator (b : Bool) (x : Fin 3) :
    (if wins b x then (1 : ℝ) else 0) =
      if x = 2 then 0 else 1/2 + sign x / 2 * sgn b := by
  cases b <;> fin_cases x <;> norm_num [wins, sgn, sign]

private theorem avg_win (e : Fin n → Fin 3) (i : Fin n) :
    avg (fun g => amp g (fun j => sign (e j)) ^ 2 *
      (if wins (g i) (e i) then (1 : ℝ) else 0)) =
      if e i = 2 then 0 else 1/2 + a0 * a (Fin n) := by
  have : Nonempty (Fin n) := ⟨i⟩
  simp only [win_indicator]
  by_cases hi : e i = 2
  · simp [hi]
  simp only [hi, ↓reduceIte]
  let s : Fin n → ℝ := fun j => sign (e j)
  have h (g : Fin n → Bool) :
      amp g s ^ 2 * (1/2 + sign (e i) / 2 * sgn (g i)) =
      amp g s ^ 2 * (1/2) + (amp g s ^ 2 * sgn (g i)) * (s i / 2) := by
    unfold s
    ring
  change avg (fun g => amp g s ^ 2 * _) = _
  simp only [h, avg_add, avg_mul_const, avg_amp_sq s (fun j => sign_sq (e j)),
    avg_amp_sq_sign]
  have hs : s i * s i = 1 := sign_sq _
  linear_combination a0 * a (Fin n) * hs

private theorem expected_win (i : Fin n) :
    (∑ z : Outcome n, weight z *
      (if wins (z.1 i) (z.2 i) then (1 : ℝ) else 0)) =
      (1 + 2 * a0 * a (Fin n)) / 3 := by
  rw [sum_weight_mul]
  simp only [avg_win]
  rw [avg_entry i (fun x => if x = 2 then 0 else 1/2 + a0 * a (Fin n))]
  norm_num
  ring

private theorem scale_sqrt (n : ℕ) :
    (n : ℝ) * (2 * a0 * a (Fin n)) = Real.sqrt n := by
  have h : 0 ≤ (n : ℝ) * (2 * a0 * a (Fin n)) := by unfold a0 a; positivity
  rw [← Real.sqrt_sq h]
  congr 1
  simp only [mul_pow, a0_sq, a_sq, Fintype.card_fin]
  by_cases hn : (n : ℝ) = 0
  · simp [hn]
  field_simp

/-- Expected number of exact Bell pairs before accounting for the seed. -/
theorem weight_mean (n : ℕ) :
    (∑ z : Outcome n, weight z * (yieldCount z : ℝ)) = (n + Real.sqrt n) / 3 := by
  simp only [yieldCount, count, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [expected_win, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← scale_sqrt]
  ring

theorem weight_gain :
    (1386 : ℝ) < ∑ z : Outcome 4095, weight z * (yieldCount z : ℝ) := by
  rw [weight_mean]
  have h : (63 : ℝ) < Real.sqrt 4095 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  push_cast
  linarith

end E17.Weak
