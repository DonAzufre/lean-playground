module

public import LeanPlayground.A36.Mirror.Double
public import LeanPlayground.A36.Mirror.Weights
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The principal-principal entries

Away from the two exceptional ratios the Fourier transform of a principal
character is constant. Only two one-point corrections need to be summed.
-/

@[expose] public noncomputable section

namespace A36.Mirror

open Finset ThreePrime
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

private def cost (z : ZMod p) : ℝ := if z = 0 then p-1 else -1

private theorem principal_pair (hp : 11 ≤ p) (x y z w : ZMod p) :
    paired 1 1 x y z w = (↑(let l := (p:ℝ)-1
      if x = 0 ∧ y = 0 then l^3 else
      if x = 0 ∨ y = 0 then l*cost z*cost w else
      l*cost z*cost w+(l-cost z)*cost w+cost z*(l-cost w)) : ℂ) := by
  have he (u v : ZMod p) (hu : u ≠ 0) :
      transform (1 : MulChar (ZMod p) ℂ) (u*v) = ↑(cost v) := by
    by_cases hv : v = 0 <;> simp [transform_principal, cost, hu, hv]
  have hsum : (∑ r, (1 : MulChar (ZMod p) ℂ) r) = (p:ℂ)-1 := by
    rw [MulChar.sum_one_eq_card_units, Fintype.card_units, ZMod.card,
      Nat.cast_sub (NeZero.one_le (n := p)), Nat.cast_one]
  unfold paired
  rw [inv_one]
  by_cases h₀ : x = 0 ∧ y = 0
  · obtain ⟨rfl,rfl⟩ := h₀
    simp only [mul_zero, add_zero, sub_zero, zero_mul, transform_principal, ite_true, and_self,
      ← sum_mul, hsum]
    push_cast
    ring
  rw [ite_eq_right h₀]
  by_cases h₁ : x = 0 ∨ y = 0
  · rw [ite_eq_left h₁]
    push_cast
    rw [← hsum, sum_mul, sum_mul]
    refine sum_congr rfl fun r _ => ?_
    by_cases hr : r = 0
    · simp [hr, MulChar.map_zero]
    have hx : r*x+y ≠ 0 ∧ r*x-y ≠ 0 := by
      rcases h₁ with h|h
      · have hy : y ≠ 0 := fun hy => h₀ ⟨h,hy⟩
        simp [h, hy]
      · have hx : x ≠ 0 := fun hx => h₀ ⟨hx,h⟩
        simp [h, hx, hr]
    rw [he _ _ hx.1, he _ _ hx.2]
  rw [ite_eq_right h₁]
  obtain ⟨hx,hy⟩ := not_or.mp h₁
  let r₁ := -y/x
  let r₂ := y/x
  have hr₁ : r₁ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hy) hx
  have hr₂ : r₂ ≠ 0 := div_ne_zero hy hx
  have hne : r₁ ≠ r₂ := by
    intro h
    have hneg := (div_left_inj₀ hx).mp h
    exact (mul_ne_zero (prime_two_ne hp) hy) (by linear_combination -hneg)
  have plus (r : ZMod p) : r*x+y = 0 ↔ r = r₁ := by
    rw [← eq_neg_iff_add_eq_zero, eq_div_iff hx]
  have minus (r : ZMod p) : r*x-y = 0 ↔ r = r₂ := by
    rw [sub_eq_zero, eq_div_iff hx]
  have hterm (r : ZMod p) :
      (1 : MulChar (ZMod p) ℂ) r * transform (1 : MulChar (ZMod p) ℂ) ((r*x+y)*z) *
        transform (1 : MulChar (ZMod p) ℂ) ((r*x-y)*w) =
      (1 : MulChar (ZMod p) ℂ) r * ↑(cost z) * ↑(cost w) +
      (if r = r₁ then ((p:ℂ)-1-cost z)*cost w else 0) +
      (if r = r₂ then (cost z:ℂ)*(p-1-cost w) else 0) := by
    by_cases h : r = r₁
    · subst r
      rw [he _ _ (mt (minus _).mp hne), (plus _).mpr rfl, zero_mul,
        transform_principal, MulChar.one_apply (isUnit_iff_ne_zero.mpr hr₁)]
      simp only [ite_true, ite_eq_right hne]
      ring
    rw [he _ _ (mt (plus _).mp h), ite_eq_right h]
    by_cases h' : r = r₂
    · subst r
      rw [(minus _).mpr rfl, zero_mul, transform_principal,
        MulChar.one_apply (isUnit_iff_ne_zero.mpr hr₂)]
      simp only [ite_true]
      ring
    rw [he _ _ (mt (minus _).mp h'), ite_eq_right h', add_zero, add_zero]
  simp only [hterm, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← sum_mul, hsum]
  push_cast
  rfl

theorem norm_kernel (hp : 11 ≤ p) (χ ψ : MulChar (ZMod p) ℂ) (x y z w : ZMod p) :
    ‖kernel χ ψ x y z w‖ = ‖paired χ ψ x y z w‖ / (p-1:ℝ)^3 := by
  have h : 0 ≤ (p:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ p by omega))
  rw [kernel_paired, norm_div, norm_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h]

theorem principal_entry (hp : 11 ≤ p) (x y z w : ZMod p) :
    ‖kernel 1 1 x y z w‖ ≤ entry 1 1 x y z w := by
  rw [norm_kernel hp, principal_pair hp, Complex.norm_real, Real.norm_eq_abs]
  have h : 11 ≤ (p:ℝ) := by exact_mod_cast hp
  have hl : 0 < (p:ℝ)-1 := by linarith
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hz : z = 0 <;> by_cases hw : w = 0
  all_goals simp [entry, table, nz, cost, hx, hy, hz, hw, abs_of_pos hl]
  all_goals field_simp
  all_goals ring_nf
  all_goals first | exact le_rfl | rw [abs_le]; constructor <;> linarith

end A36.Mirror
