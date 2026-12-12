module

public import LeanPlayground.A36.Mirror.Average
public import LeanPlayground.A36.Mirror.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Reduction of prime reflection sums to a single ratio

Integrating the two right-hand characters gives two unnormalized
Fourier transforms. A common rescaling of their arguments contributes
reciprocal factors, leaving only the ratio of the two left units.
-/

@[expose] public noncomputable section

namespace A36.Mirror

open Finset ThreePrime
open scoped Classical

variable {p : ℕ} [hpr : Fact p.Prime]

theorem sum_units_eq (f : ZMod p → ℂ) (hf : f 0 = 0) :
    (∑ a : (ZMod p)ˣ, f a.val) = ∑ a, f a := by
  let e : (ZMod p)ˣ ↪ ZMod p := ⟨Units.val, Units.val_injective⟩
  have h : univ.map e = univ.erase 0 := by
    ext x
    simp only [mem_map, mem_univ, true_and, mem_erase, and_true]
    exact ⟨fun ⟨a,ha⟩ => ha ▸ a.ne_zero, fun hx => ⟨Units.mk0 x hx, rfl⟩⟩
  have ht := sum_erase_add (f := f) univ (mem_univ (0 : ZMod p))
  rw [hf, add_zero, ← h, sum_map] at ht
  exact ht

private theorem transform_shift (χ : MulChar (ZMod p) ℂ) (a : (ZMod p)ˣ) (u : ZMod p) :
    transform χ (a.val * u) = χ⁻¹ a.val * transform χ u := by
  rw [transform, transform, mul_sum]
  symm
  refine Fintype.sum_bijective _ a⁻¹.mulLeft_bijective _ _ fun x => ?_
  rw [map_mul χ, MulChar.inv_apply', Units.val_inv_eq_inv_val, ← mul_assoc,
    show a.val * u * ((a.val)⁻¹ * x) = u*x by
      rw [mul_mul_mul_comm, mul_inv_cancel₀ a.ne_zero, one_mul]]

theorem transform_nonprincipal (χ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (u : ZMod p) :
    transform χ u = χ⁻¹ u * gaussSum χ character := by
  by_cases h : u = 0
  · simp [h, transform, MulChar.map_zero, MulChar.sum_eq_zero_of_ne_one hχ]
  exact gaussSum_mulShift_eq χ character (Units.mk0 u h)

theorem transform_principal (u : ZMod p) :
    transform (1 : MulChar (ZMod p) ℂ) u = (if u = 0 then (p:ℂ) else 0) - 1 := by
  rw [← sum_character]
  apply eq_sub_iff_add_eq.mpr
  have hterm (a : ZMod p) :
      (1 : MulChar (ZMod p) ℂ) a * character (u*a) + (if a = 0 then 1 else 0) =
      character (a*u) := by
    by_cases h : a = 0
    · simp [h, MulChar.map_zero]
    rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr h), one_mul, ite_eq_right h, add_zero, mul_comm]
  simpa [transform, sum_add_distrib] using
    (sum_congr (s₁ := univ) rfl fun a _ => hterm a)

theorem gauss_pair_norm (ψ : MulChar (ZMod p) ℂ) (hψ : ψ ≠ 1) :
    ‖gaussSum ψ character * gaussSum ψ⁻¹ character‖ = (p:ℝ) := by
  have hc : (character (n := p)).IsPrimitive := AddChar.IsPrimitive.of_ne_one <| by
    intro he
    have h : character (1 : ZMod p) = 1 := by rw [he]; rfl
    exact one_ne_zero ((character_eq_one_iff _).mp h)
  rw [← mul_gaussSum_inv_eq_gaussSum ψ⁻¹ character, mul_left_comm,
    gaussSum_mul_gaussSum_eq_card hψ hc, ZMod.card, norm_mul,
    norm_unit _ (neg_ne_zero.mpr one_ne_zero), one_mul, Complex.norm_natCast]

/-- The remaining one-dimensional sum, with unnormalized Gauss transforms. -/
def paired (χ ψ : MulChar (ZMod p) ℂ) (x y z w : ZMod p) : ℂ :=
  ∑ r, χ r * transform ψ ((r*x+y)*z) * transform (ψ⁻¹ : MulChar (ZMod p) ℂ) ((r*x-y)*w)

private theorem remove_second (χ ψ : MulChar (ZMod p) ℂ) (x y z w : ZMod p)
    (b : (ZMod p)ˣ) :
    (∑ a : (ZMod p)ˣ, χ a.val * χ⁻¹ b.val * transform ψ ((a.val*x+b.val*y)*z) *
      transform (ψ⁻¹ : MulChar (ZMod p) ℂ) ((a.val*x-b.val*y)*w)) = paired χ ψ x y z w := by
  unfold paired
  rw [← sum_units_eq _ (by simp [MulChar.map_zero])]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft b) _ _ fun a => ?_
  rw [show Equiv.mulLeft b a = b * a from rfl, Units.val_mul, map_mul,
    show (b.val*a.val*x+b.val*y)*z = b.val*((a.val*x+y)*z) by ring,
    show (b.val*a.val*x-b.val*y)*w = b.val*((a.val*x-y)*w) by ring,
    transform_shift ψ b, transform_shift ψ⁻¹ b, inv_inv]
  linear_combination
    -χ a.val * transform ψ ((a.val*x+y)*z) * transform (ψ⁻¹ : MulChar (ZMod p) ℂ) ((a.val*x-y)*w) *
    (ψ b.val * ψ⁻¹ b.val) * mulChar_cancel χ b -
    χ a.val * transform ψ ((a.val*x+y)*z) * transform (ψ⁻¹ : MulChar (ZMod p) ℂ) ((a.val*x-y)*w) * mulChar_cancel ψ b

theorem kernel_paired (χ ψ : MulChar (ZMod p) ℂ) (x y z w : ZMod p) :
    kernel χ ψ x y z w = paired χ ψ x y z w / (p-1:ℂ)^3 := by
  have hu (φ : MulChar (ZMod p) ℂ) (u : ZMod p) :
      unitAvg (fun a : (ZMod p)ˣ => φ a.val * character (u*a.val)) =
      (p.totient:ℂ)⁻¹ * transform φ u := by
    rw [unitAvg, transform, ← sum_units_eq _ (by simp [MulChar.map_zero])]
  have hi (a b : (ZMod p)ˣ) :
      (unitAvg fun c => unitAvg fun d =>
        χ a.val * χ⁻¹ b.val * ψ c.val * ψ⁻¹ d.val *
          character ((a.val*x+b.val*y)*(c.val*z) + (a.val*x-b.val*y)*(d.val*w))) =
      (p.totient:ℂ)⁻¹^2 * (χ a.val * χ⁻¹ b.val *
        transform ψ ((a.val*x+b.val*y)*z) * transform (ψ⁻¹ : MulChar (ZMod p) ℂ) ((a.val*x-b.val*y)*w)) := by
    let U := (a.val*x+b.val*y)*z
    let V := (a.val*x-b.val*y)*w
    calc
      _ = unitAvg fun c => unitAvg fun d => χ a.val * χ⁻¹ b.val *
          (ψ c.val * character (U*c.val)) * (ψ⁻¹ d.val * character (V*d.val)) := by
        refine unitAvg_congr fun c => unitAvg_congr fun d => ?_
        rw [AddChar.map_add_eq_mul, mul_comm c.val z, mul_comm d.val w,
          ← mul_assoc _ z, ← mul_assoc _ w]
        unfold U V
        ring
      _ = _ := by
        simp only [mul_unitAvg, unitAvg_mul, hu]
        unfold U V
        ring
  rw [kernel, unitAvg_comm]
  simp_rw [hi, mul_unitAvg]
  have he (b : (ZMod p)ˣ) :
      (unitAvg fun a : (ZMod p)ˣ => χ a.val * χ⁻¹ b.val *
        transform ψ ((a.val*x+b.val*y)*z) * transform (ψ⁻¹ : MulChar (ZMod p) ℂ) ((a.val*x-b.val*y)*w)) =
      (p.totient:ℂ)⁻¹ * paired χ ψ x y z w := by
    rw [unitAvg, remove_second]
  simp_rw [he, unitAvg_const]
  rw [Nat.totient_prime hpr.out, Nat.cast_sub hpr.out.one_le, Nat.cast_one,
    div_eq_mul_inv, ← inv_pow]
  ring

end A36.Mirror
