module

public import LeanPlayground.A36.Mirror.Weights
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Arithmetic of the prime reflection matrix

Each index is zero for the origin and one for the unit shell. Summing
over the two free indices gives a bound independent of the second
character. The choice of weights equates the two competing estimates
when both fixed indices lie in the unit shell.
-/

@[expose] public noncomputable section

namespace A36.Mirror.PrimeTable

def H (p : ℕ) (l : ℝ) (a : Bool) (j : ℕ) : ℝ :=
  if a then 1 else if j = 0 then l * amp p - 2 else 1

def row (p : ℕ) (l : ℝ) (a : Bool) (i j : ℕ) : ℝ :=
  if i = 0 then
    if j = 0 then 3*l+1 else l*(p+2)
  else if a then
    if j = 0 then l*(p+2) else 3*p*l
  else
    if j = 0 then p*l/(l*amp p-2) else p*l^2*amp p

def total (p : ℕ) (l : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then l*(p+5)+1 else p*l^2*amp p + p*l/(l*amp p-2)

def env (p : ℕ) (l : ℝ) (i j : ℕ) : ℝ :=
  if i = 2 ∧ j = 2 then p*l^2*amp p
  else if i+j = 3 then p*l
  else table p l true true i j

variable {p : ℕ}

private theorem amp_bounds (p : ℕ) : 54/100 ≤ amp p ∧ amp p ≤ 2/3 := by
  unfold amp
  split_ifs <;> norm_num

private theorem strong (hp : 11 ≤ p) : 5 ≤ (p-1:ℝ)*amp p := by
  have hp' : 11 ≤ (p:ℝ) := by exact_mod_cast hp
  nlinarith [(amp_bounds p).1]

theorem H_pos (hp : 11 ≤ p) (a : Bool) (j : ℕ) : 0 < H p (p-1) a j := by
  unfold H
  split_ifs <;> linarith [strong hp]

theorem table_row (hp : 11 ≤ p) (a b : Bool) (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) :
    (let l := (p-1:ℝ)
     let t := fun u v => table p l a b (i+u) (j+v) * (H p l a v / H p l a j)
     t 0 0 + t 0 1 + t 1 0 + t 1 1 ≤ row p l a i j) := by
  have hp' : 11 ≤ (p:ℝ) := by exact_mod_cast hp
  have hl : 0 < (p-1:ℝ) := by linarith
  have hd : 0 < (p-1:ℝ)*amp p-2 := by linarith [strong hp]
  have ha : 0 ≤ amp p := by linarith [(amp_bounds p).1]
  cases a <;> cases b <;> interval_cases i <;> interval_cases j
  all_goals norm_num [table, row, H]
  all_goals first | positivity | exact le_of_eq (div_eq_mul_inv _ _).symm | nlinarith

theorem row_total (hp : 11 ≤ p) (a : Bool) (i : ℕ) :
    row p (p-1) a i 0 + row p (p-1) a i 1 ≤ total p (p-1) i := by
  have hp' : 11 ≤ (p:ℝ) := by exact_mod_cast hp
  have hl : 0 < (p-1:ℝ) := by linarith
  have hd : 0 < (p-1:ℝ)*amp p-2 := by linarith [strong hp]
  by_cases hi : i = 0
  · simp [row, total, hi]
    exact le_of_eq (by ring)
  cases a
  · simp [row, total, hi, add_comm]
  simp [row, total, hi]
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  have ht := mul_le_mul_of_nonneg_left (strong hp) (show 0 ≤ p * (p-1:ℝ) by positivity)
  nlinarith

theorem table_env (hp : 11 ≤ p) (a b : Bool) (i j : ℕ) (hi : i ≤ 2) (hj : j ≤ 2) :
    table p (p-1) a b i j ≤ env p (p-1) i j := by
  have hp' : 11 ≤ (p:ℝ) := by exact_mod_cast hp
  have hl : 0 < (p-1:ℝ) := by linarith
  have ha : 0 ≤ amp p := by linarith [(amp_bounds p).1]
  have ht := mul_le_mul_of_nonneg_left (strong hp) (show 0 ≤ p * (p-1:ℝ) by positivity)
  cases a <;> cases b <;> interval_cases i <;> interval_cases j
  all_goals norm_num [table, env]
  all_goals first | positivity | nlinarith

theorem total_bound [hpr : Fact p.Prime] (hp : 11 ≤ p) :
    total p (p-1) 0 + total p (p-1) 1 ≤ (p:ℝ)^3 * factor p := by
  by_cases h11 : p = 11
  · subst p
    norm_num [total, amp, factor]
  by_cases h13 : p = 13
  · subst p
    norm_num [total, amp, factor]
  have h17 : 17 ≤ p := by
    by_contra! h16
    have hprime := hpr.out
    interval_cases p <;> norm_num at *
  have hp' : 17 ≤ (p:ℝ) := by exact_mod_cast h17
  have h7 : ¬p ≤ 7 := by omega
  simp only [factor, amp, total, h7, h11, h13, ite_false, ite_true, one_ne_zero]
  rw [← add_assoc, ← le_sub_iff_add_le', div_le_iff₀ (by linarith), ← sub_nonneg]
  let u := (p:ℝ)-17
  have hu : 0 ≤ u := sub_nonneg.mpr hp'
  convert (show 0 ≤ 27*u^4/2500 + 1817*u^3/2500 + 9178*u^2/625 +
      120101*u/1250 + 6006/125 by positivity) using 1
  unfold u
  ring

theorem env_bound (hp : 11 ≤ p) :
    (let l := (p-1:ℝ)
     let t := fun i => env p l i 0 + env p l i 1 + env p l i 1 + env p l i 2
     t 0 + t 1 + t 1 + t 2 ≤ (p:ℝ)^3 * (11/10)) := by
  have hp' : 11 ≤ (p:ℝ) := by exact_mod_cast hp
  have h := mul_le_mul_of_nonneg_left (amp_bounds p).2
    (show 0 ≤ p * (p-1:ℝ)^2 by positivity)
  norm_num [env, table]
  let u := (p:ℝ)-11
  have hu : 0 ≤ u := sub_nonneg.mpr hp'
  have hd : 0 ≤ 13*u^3/30 + 289*u^2/30 + 1619*u/30 + 293/30 := by positivity
  unfold u at hd
  linarith only [hd, h]

end A36.Mirror.PrimeTable
