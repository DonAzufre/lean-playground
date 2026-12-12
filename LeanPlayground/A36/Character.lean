module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.ZMod.Basic

/-! # The positive-sign Fourier character of the cycle

We only need arithmetic on `ZMod n` and the period of the complex exponential.
This construction avoids importing the measure-theoretic Fourier transform.
-/

@[expose] public section

namespace A36

open Complex
open scoped Real

variable {n : ℕ} [NeZero n]

/-- The character sending a residue `j` to `exp(2πij/n)`. -/
noncomputable def character : AddChar (ZMod n) ℂ where
  toFun j := exp (2 * π * I * j.val / n)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    rw [← exp_add, ← add_div, ← mul_add, ← Nat.cast_add]
    rcases lt_or_ge (a.val + b.val) n with h | h
    · rw [ZMod.val_add_of_lt h]
    · rw [ZMod.val_add_val_of_le h, Nat.cast_add, mul_add, add_div, exp_add,
        (exp_two_pi_mul_I_mul_div_eq_one_iff (NeZero.ne n)).mpr (dvd_refl n), mul_one]

theorem character_apply (j : ZMod n) :
    character j = exp (↑(2 * π * (j.val : ℝ) / (n : ℝ)) * I) := by
  change exp (2 * π * I * j.val / n) = _
  push_cast
  congr 1
  ring

/-- The exponential formula works without first reducing the index modulo `n`. -/
theorem character_natCast (m : ℕ) :
    character (m : ZMod n) = exp (2 * π * I * m / n) := by
  change exp (2 * π * I * (m : ZMod n).val / n) = _
  rw [ZMod.val_natCast]
  have h := (exp_two_pi_mul_I_mul_div_eq_one_iff (NeZero.ne n)).mpr (dvd_mul_right n (m / n))
  calc
    _ = exp (2 * π * I * (m % n : ℕ) / n) * exp (2 * π * I * (n * (m / n) : ℕ) / n) := by
      rw [h, mul_one]
    _ = _ := by rw [← exp_add, ← add_div, ← mul_add, ← Nat.cast_add, Nat.mod_add_div]

@[simp] theorem character_eq_one_iff (j : ZMod n) : character j = 1 ↔ j = 0 := by
  change exp (2 * π * I * j.val / n) = 1 ↔ _
  rw [exp_two_pi_mul_I_mul_div_eq_one_iff (NeZero.ne n), Nat.dvd_iff_mod_eq_zero,
    Nat.mod_eq_of_lt j.val_lt, ZMod.val_eq_zero]

theorem injective_character : Function.Injective (character (n := n)) :=
  AddChar.injective_iff.mpr fun j => (character_eq_one_iff j).mp

/-- Orthogonality of the Fourier modes, including the zero frequency. -/
theorem sum_character (r : ZMod n) :
    (∑ j : ZMod n, character (j * r)) = if r = 0 then (n : ℂ) else 0 := by
  by_cases hr : r = 0
  · simp [hr, ZMod.card]
  rw [ite_eq_right hr]
  simp_rw [mul_comm _ r]
  refine (AddChar.sum_eq_zero_iff_ne_zero (ψ := character.mulShift r)).mpr ?_
  exact AddChar.ne_zero_iff.mpr ⟨1, by simp [hr]⟩

end A36
