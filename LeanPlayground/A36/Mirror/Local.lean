module

public import LeanPlayground.A36.Mirror.Quadratic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A local reflection estimate via two involutions

The fractional linear map exchanges negation with inversion. Averaging
the two changes of variables projects each character onto a signed
combination of itself and its inverse. The two components are orthogonal
unless the character is quadratic.
-/

@[expose] public noncomputable section

namespace A36.Mirror

open Finset
open scoped ComplexConjugate

variable {p : ℕ} [Fact p.Prime]

private def mob (x : ZMod p) := (x+1)/(x-1)

private theorem mob_inv (x : ZMod p) (hx : x ≠ 0) : mob x⁻¹ = -mob x := by
  by_cases hx1 : x = 1
  · simp [mob, hx1]
  have h : x⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using hx1)
  unfold mob
  have h' := sub_ne_zero.mpr hx1
  field_simp
  ring

private theorem mob_neg (x : ZMod p) : mob (-x) = (mob x)⁻¹ := by
  unfold mob
  rw [show -x+1 = -(x-1) by ring, show -x-1 = -(x+1) by ring, neg_div_neg_eq,
    inv_div]

private def swap (x : ZMod p) := if x = 1 then 1 else mob x

theorem prime_two_ne (hp : 11 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hnat : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  have : p ≤ 2 := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp hnat)
  omega

private theorem swap_involutive (hp : 11 ≤ p) : Function.Involutive (swap (p := p)) := by
  have h2 := prime_two_ne hp
  intro x
  by_cases h : x = 1
  · simp [swap, h]
  have h' : x-1 ≠ 0 := sub_ne_zero.mpr h
  have h1 : mob x ≠ 1 := by
    rw [mob, ne_eq, div_eq_iff h']
    intro he
    exact h2 (by linear_combination he)
  have hs : swap x = mob x := ite_eq_right h
  rw [hs, swap, ite_eq_right h1, mob, div_eq_iff (sub_ne_zero.mpr h1)]
  unfold mob
  field_simp
  ring

private theorem exchange (hp : 11 ≤ p) (χ ψ : MulChar (ZMod p) ℂ) :
    (∑ x, χ x * ψ (mob x)) = ∑ y, ψ y * χ (mob y) := by
  refine Fintype.sum_bijective swap (swap_involutive hp).bijective _ _ fun x => ?_
  by_cases h : x = 1
  · simp [swap, h, mob, MulChar.map_zero]
  have hs : swap x = mob x := ite_eq_right h
  have ht := swap_involutive hp x
  have hh : swap x ≠ 1 := fun hu => h (by rw [← ht, hu]; simp [swap])
  rw [swap, ite_eq_right hh] at ht
  rw [ht, hs, mul_comm]

private def signed (χ ψ : MulChar (ZMod p) ℂ) (x : ZMod p) :=
  χ x + ψ (-1) * χ⁻¹ x

private theorem norm_signed (χ ψ : MulChar (ZMod p) ℂ) (hχ : χ^2 ≠ 1) :
    ∑ x, ‖signed χ ψ x‖^2 = 2*((p:ℝ)-1) := by
  have hχ' : (χ⁻¹)^2 ≠ 1 := by rwa [inv_pow, inv_ne_one]
  have hconj (φ : MulChar (ZMod p) ℂ) (a : ZMod p) : conj (φ a) = φ⁻¹ a :=
    φ.star_apply' a
  have ht : ψ⁻¹ (-1) = ψ (-1) := by rw [MulChar.inv_apply', inv_neg, inv_one]
  have hs : ψ (-1) ^ 2 = 1 := by rw [← map_pow, neg_sq, one_pow, map_one]
  have hEq (x : ZMod p) : (↑(‖signed χ ψ x‖^2) : ℂ) =
      2*(1 : MulChar (ZMod p) ℂ) x + ψ (-1) * ((χ^2) x + ((χ⁻¹)^2) x) := by
    have he : (1 : MulChar (ZMod p) ℂ) x = χ x * χ⁻¹ x := by
      rw [← MulChar.mul_apply, mul_inv_cancel]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [signed, map_add, map_mul, hconj, ht, inv_inv, he,
      MulChar.pow_apply' _ (by decide : 2 ≠ 0)]
    linear_combination χ x * χ⁻¹ x * hs
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [hEq, sum_add_distrib, ← mul_sum, MulChar.sum_one_eq_card_units,
    MulChar.sum_eq_zero_of_ne_one hχ, MulChar.sum_eq_zero_of_ne_one hχ',
    Fintype.card_units, ZMod.card, Nat.cast_sub (NeZero.one_le (n := p))]
  push_cast
  ring

private theorem signed_product (χ ψ : MulChar (ZMod p) ℂ) :
    ∑ x, signed χ ψ x * signed ψ χ (mob x) = 4 * ∑ x, χ x * ψ (mob x) := by
  have neg (x : ZMod p) : χ (-x) * ψ (mob (-x)) = χ x * (χ (-1) * ψ⁻¹ (mob x)) := by
    rw [mob_neg, ← MulChar.inv_apply', ← neg_one_mul x, map_mul]
    ring
  have inv (x : ZMod p) : χ x⁻¹ * ψ (mob x⁻¹) = ψ (-1) * χ⁻¹ x * ψ (mob x) := by
    by_cases h : x = 0
    · simp [h, MulChar.map_zero]
    rw [mob_inv _ h, ← MulChar.inv_apply', ← neg_one_mul (mob x), map_mul]
    ring
  have both (x : ZMod p) : χ (-x⁻¹) * ψ (mob (-x⁻¹)) =
      ψ (-1) * χ⁻¹ x * (χ (-1) * ψ⁻¹ (mob x)) := by
    by_cases h : x = 0
    · simp [h, MulChar.map_zero]
    rw [neg, mob_inv _ h, ← MulChar.inv_apply', ← neg_one_mul (mob x), map_mul,
      MulChar.inv_apply' ψ (-1), inv_neg, inv_one]
    ring
  let f (x : ZMod p) := χ x * ψ (mob x)
  calc
    _ = ∑ x : ZMod p, (f x + f (-x) + f x⁻¹ + f (-x⁻¹)) := by
      refine sum_congr rfl fun x _ => ?_
      unfold f signed
      rw [neg, inv, both]
      ring
    _ = _ := by
      have hneg : ∑ x, f (-x) = ∑ x, f x := Equiv.sum_comp (Equiv.neg _) f
      have hinv (g : ZMod p → ℂ) : ∑ x, g x⁻¹ = ∑ x, g x := Equiv.sum_comp (Equiv.inv _) g
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, hneg, hinv f, hinv (fun x => f (-x)), hneg]
      unfold f
      ring

private theorem nonquadratic (hp : 11 ≤ p) (χ ψ : MulChar (ZMod p) ℂ)
    (hχ : χ^2 ≠ 1) (hψ : ψ^2 ≠ 1) :
    ‖∑ x, χ x * ψ (mob x)‖ ≤ ((p:ℝ)-1)/2 := by
  have h : 2 * ‖∑ x, signed χ ψ x * signed ψ χ (mob x)‖ ≤
      ∑ x, (‖signed χ ψ x‖^2 + ‖signed ψ χ (swap x)‖^2) := by
    refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) zero_le_two) ?_
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    by_cases h : x = 1
    · simp only [h, show mob (1 : ZMod p) = 0 by simp [mob], signed, MulChar.map_zero,
        mul_zero, add_zero, norm_zero]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
    · rw [norm_mul, swap, ite_eq_right h]
      nlinarith [sq_nonneg (‖signed χ ψ x‖ - ‖signed ψ χ (mob x)‖)]
  rw [sum_add_distrib, Fintype.sum_bijective swap (swap_involutive hp).bijective _
    (fun y => ‖signed ψ χ y‖^2) (fun y => rfl), norm_signed χ ψ hχ, norm_signed ψ χ hψ,
    signed_product, norm_mul] at h
  norm_num at h
  linarith

/-- A bound independent of the order of the two nontrivial characters. -/
theorem nontrivial (hp : 11 ≤ p) (χ ψ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (hψ : ψ ≠ 1) :
    ‖∑ x : ZMod p, χ x * ψ ((x+1)/(x-1))‖ ≤ max (((p:ℝ)-1)/2) (2*Real.sqrt p) := by
  by_cases h₂ : ψ^2 = 1
  · exact le_max_of_le_right (quadratic_bound hp χ ψ hχ hψ h₂)
  by_cases h₁ : χ^2 = 1
  · change ‖∑ x, χ x * ψ (mob x)‖ ≤ _
    rw [exchange hp χ ψ]
    exact le_max_of_le_right (quadratic_bound hp ψ χ hψ hχ h₁)
  exact le_max_of_le_left (nonquadratic hp χ ψ h₁ h₂)

/-- For one principal character only the two missing terms remain. -/
theorem principal (hp : 11 ≤ p) (ψ : MulChar (ZMod p) ℂ) (hψ : ψ ≠ 1) :
    ‖∑ x : ZMod p, (1 : MulChar (ZMod p) ℂ) x * ψ ((x+1)/(x-1))‖ ≤ 2 := by
  have h₁ : (1 : ZMod p) ≠ -1 := fun h => prime_two_ne hp (by
    rw [← one_add_one_eq_two, h] at *
    linear_combination h)
  have evalTerm (x : ZMod p) : ψ x * (1 : MulChar (ZMod p) ℂ) (mob x) =
      ψ x - (if x = 1 then ψ 1 else 0) - (if x = -1 then ψ (-1) else 0) := by
    by_cases h : x = 1
    · simp [h, h₁, mob, MulChar.map_zero]
    by_cases h' : x = -1
    · simp [h', h₁.symm, mob, MulChar.map_zero]
    have hu : IsUnit (mob x) := isUnit_iff_ne_zero.mpr (div_ne_zero
      (fun he => h' (eq_neg_of_add_eq_zero_left he)) (sub_ne_zero.mpr h))
    simp only [MulChar.one_apply hu, ite_eq_right h, ite_eq_right h', sub_zero, mul_one]
  change ‖∑ x, (1 : MulChar (ZMod p) ℂ) x * ψ (mob x)‖ ≤ _
  rw [exchange hp 1 ψ]
  simp only [evalTerm, sum_sub_distrib, MulChar.sum_eq_zero_of_ne_one hψ,
    sum_ite_eq', mem_univ, ite_true, zero_sub]
  exact (norm_sub_le _ _).trans (by
    rw [norm_neg, map_one, norm_one, norm_unit ψ (neg_ne_zero.mpr one_ne_zero)]
    norm_num)

end A36.Mirror
