module

public import LeanPlayground.A36.Mirror.Principal
import LeanPlayground.A36.Mirror.Symmetry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Entrywise bounds at prime order

The nonprincipal Gauss factors split off exactly. Where both left
coordinates are nonzero, their ratio reduces the remaining sum to
the character estimate. On the other strata the summand is constant
up to a single character.
-/

@[expose] public noncomputable section

namespace A36.Mirror

open Finset ThreePrime
open scoped Classical

variable {p : ℕ} [hpr : Fact p.Prime]

private def mix (χ ψ : MulChar (ZMod p) ℂ) (x y : ZMod p) : ℂ :=
  ∑ r, χ r * (ψ⁻¹ (r*x+y) * ψ (r*x-y))

private theorem paired_mix (χ ψ : MulChar (ZMod p) ℂ) (hψ : ψ ≠ 1) (x y z w : ZMod p) :
    paired χ ψ x y z w = (gaussSum ψ character * gaussSum ψ⁻¹ character) *
      (ψ⁻¹ z * ψ w) * mix χ ψ x y := by
  rw [paired, mix, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [transform_nonprincipal _ hψ, transform_nonprincipal _ (inv_ne_one.mpr hψ),
    inv_inv, map_mul (ψ⁻¹), map_mul ψ]
  ring

private theorem mix_single (hp : 11 ≤ p) (χ ψ : MulChar (ZMod p) ℂ) (x y : ZMod p)
    (hxy : x = 0 ∨ y = 0) :
    ‖mix χ ψ x y‖ ≤ if χ = 1 then (p:ℝ)-1 else 0 := by
  have hs : ‖∑ r, χ r‖ = if χ = 1 then (p:ℝ)-1 else 0 := by
    by_cases hχ : χ = 1
    · subst χ
      rw [ite_eq_left rfl, MulChar.sum_one_eq_card_units, Fintype.card_units, ZMod.card,
        Complex.norm_natCast, Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one]
    rw [ite_eq_right hχ, MulChar.sum_eq_zero_of_ne_one hχ, norm_zero]
  rw [← hs, mix]
  rcases hxy with hx|hy
  · simp only [hx, mul_zero, zero_add, zero_sub, ← sum_mul]
    by_cases h : y = 0
    · simp [h, MulChar.map_zero]
    rw [norm_mul, norm_mul, norm_unit _ h, norm_unit _ (neg_ne_zero.mpr h), one_mul, mul_one]
  · by_cases hx : x = 0
    · simp [hx, hy, MulChar.map_zero]
    refine le_of_eq (congrArg norm (sum_congr rfl fun r _ => ?_))
    by_cases h : r = 0
    · simp [h, MulChar.map_zero]
    rw [hy, add_zero, sub_zero, ← MulChar.mul_apply, inv_mul_cancel,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr (mul_ne_zero h hx)), mul_one]

private theorem limit_le_amp (hp : 11 ≤ p) :
    max (((p:ℝ)-1)/2) (2*Real.sqrt p) ≤ (p-1:ℝ)*amp p := by
  have h : 11 ≤ (p:ℝ) := by exact_mod_cast hp
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)
  by_cases h11 : p = 11
  · subst p
    norm_num [amp] at hs ⊢
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 11 by norm_num)]
  by_cases h13 : p = 13
  · subst p
    norm_num [amp] at hs ⊢
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 13 by norm_num)]
  have hl : 17 ≤ (p:ℝ) := by
    have hn : 17 ≤ p := by
      by_contra! h16
      have hpr' := hpr.out
      interval_cases p <;> norm_num at *
    exact_mod_cast hn
  rw [amp, ite_eq_right h11, ite_eq_right h13, max_le_iff]
  constructor
  · linarith
  · nlinarith [sq_nonneg ((p:ℝ)-17), Real.sqrt_nonneg (p:ℝ)]

private theorem mix_both (hp : 11 ≤ p) (χ ψ : MulChar (ZMod p) ℂ) (hψ : ψ ≠ 1)
    (x y : ZMod p) (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖mix χ ψ x y‖ ≤ if χ = 1 then 2 else (p-1:ℝ)*amp p := by
  have hyx : y/x ≠ 0 := div_ne_zero hy hx
  have he : mix χ ψ x y = χ (y/x) * ∑ r : ZMod p, χ r * ψ⁻¹ ((r+1)/(r-1)) := by
    rw [mix, mul_sum]
    symm
    refine Fintype.sum_bijective _ (mulLeft_bijective₀ (y/x) hyx) _ _ fun r => ?_
    rw [map_mul χ, show y/x*r*x+y = y*(r+1) by field_simp,
      show y/x*r*x-y = y*(r-1) by field_simp, map_mul (ψ⁻¹), map_mul ψ,
      mul_mul_mul_comm (ψ⁻¹ y), ← MulChar.mul_apply, inv_mul_cancel,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr hy), one_mul, div_eq_mul_inv (r+1),
      map_mul (ψ⁻¹), ← MulChar.inv_apply', inv_inv, mul_assoc]
  rw [he, norm_mul, norm_unit χ hyx, one_mul]
  by_cases hχ : χ = 1
  · rw [ite_eq_left hχ, hχ]
    exact principal hp _ (inv_ne_one.mpr hψ)
  rw [ite_eq_right hχ]
  exact (nontrivial hp χ ψ⁻¹ hχ (inv_ne_one.mpr hψ)).trans (limit_le_amp hp)

private theorem right_nonprincipal (hp : 11 ≤ p) (χ ψ : MulChar (ZMod p) ℂ) (hψ : ψ ≠ 1)
    (x y z w : ZMod p) : ‖kernel χ ψ x y z w‖ ≤ entry χ ψ x y z w := by
  have h : 11 ≤ (p:ℝ) := by exact_mod_cast hp
  have hl : 0 < (p:ℝ)-1 := by linarith
  rw [norm_kernel hp, paired_mix χ ψ hψ, norm_mul, norm_mul, gauss_pair_norm ψ hψ]
  by_cases hz : z = 0
  · by_cases hw : w = 0 <;> simp [hz, hw, entry, table, nz, hψ, MulChar.map_zero]
  by_cases hw : w = 0
  · simp [hz, hw, entry, table, nz, hψ, MulChar.map_zero]
  rw [norm_mul, norm_unit _ hz, norm_unit _ hw, mul_one, mul_one]
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · by_cases hc : χ = 1 <;> simp [hx, hy, hz, hw, mix, entry, table, nz, hc, hψ, MulChar.map_zero]
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mix_single hp χ ψ x y (.inl hx)) (Nat.cast_nonneg p)) (by positivity)) ?_
    by_cases hc : χ = 1 <;> simp [hx, hy, hz, hw, entry, table, nz, hc, hψ]
  by_cases hy : y = 0
  · refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mix_single hp χ ψ x y (.inr hy)) (Nat.cast_nonneg p)) (by positivity)) ?_
    by_cases hc : χ = 1 <;> simp [hx, hy, hz, hw, entry, table, nz, hc, hψ]
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mix_both hp χ ψ hψ x y hx hy) (Nat.cast_nonneg p)) (by positivity)) ?_
  by_cases hc : χ = 1 <;> simp [hx, hy, hz, hw, entry, table, nz, hc, hψ]
  all_goals field_simp
  all_goals exact le_of_eq (by ring)

/-- Entrywise bound for every pattern of zero coordinates and principal characters. -/
theorem kernel_le_entry (hp : 11 ≤ p) (χ ψ : MulChar (ZMod p) ℂ) (x y z w : ZMod p) :
    ‖kernel χ ψ x y z w‖ ≤ entry χ ψ x y z w := by
  by_cases hψ : ψ = 1
  · subst ψ
    by_cases hχ : χ = 1
    · subst χ
      exact principal_entry hp x y z w
    rw [kernel_flip]
    convert right_nonprincipal hp 1 χ hχ z w x y using 1
    simp only [entry, table, hχ, decide_false, decide_true, Bool.false_eq_true,
      ite_false, ite_true, add_comm (nz z + nz w)]
  exact right_nonprincipal hp χ ψ hψ x y z w

end A36.Mirror
