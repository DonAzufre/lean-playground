module

public import LeanPlayground.A36.Mirror.Higher
public import LeanPlayground.A36.Mirror.Symmetry
import Mathlib.Tactic.FieldSimp

/-!
# The contribution with a unit on each side

The four-unit term is a stationary character sum. With one nonunit
both Gauss sums have unit frequency. With exactly one nonunit on
each side their product vanishes.
-/

@[expose] public noncomputable section

namespace A36.Mirror

open Finset ThreePrime

section General

variable {n : ℕ} [NeZero n]

private theorem sum_char (χ : MulChar (ZMod n) ℂ) (f : ZMod n → ℂ) :
    ∑ u : (ZMod n)ˣ, χ u.val * f u.val = ∑ x, χ x * f x := by
  rw [← sum_subset (subset_univ {x : ZMod n | IsUnit x})]
  · refine sum_bij (fun a _ => a.val) (fun a _ => mem_filter.mpr ⟨mem_univ _,a.isUnit⟩)
      (fun _ _ _ _ h => Units.val_injective h) (fun x hx => ?_) (fun _ _ => rfl)
    exact ⟨(mem_filter.mp hx).2.unit, mem_univ _, rfl⟩
  · intro x hx hux
    rw [χ.map_nonunit (fun h => hux (mem_filter.mpr ⟨hx,h⟩)), zero_mul]

private def coeff (χ ψ : MulChar (ZMod n) ℂ) (x y z w a b : ZMod n) : ℂ :=
  χ a * χ⁻¹ b * transform ψ ((a*x+b*y)*z) * transform (ψ⁻¹ : MulChar _ ℂ) ((a*x-b*y)*w)

private theorem kernel_eq (χ ψ : MulChar (ZMod n) ℂ) (x y z w : ZMod n) :
    kernel χ ψ x y z w = ((n.totient : ℂ)⁻¹)^4 *
      ∑ a : (ZMod n)ˣ, ∑ b : (ZMod n)ˣ, coeff χ ψ x y z w a.val b.val := by
  have h (φ : MulChar (ZMod n) ℂ) (v : ZMod n) :
      transform φ v = ∑ u : (ZMod n)ˣ, φ u.val * character (v*u.val) :=
    (sum_char φ (fun i => character (v*i))).symm
  simp only [kernel, unitAvg, coeff, h, ← mul_sum, pow_succ, pow_zero, one_mul,
    mul_assoc]
  congr 4
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  rw [AddChar.map_add_eq_mul, mul_comm c.val z, mul_comm d.val w]
  ring

private theorem kernel_eq_one (χ ψ : MulChar (ZMod n) ℂ) :
    kernel χ ψ 1 1 1 1 = ((n.totient : ℂ)⁻¹)^4 *
      ∑ a, ∑ b, χ a * χ⁻¹ b * transform ψ (a+b) * transform (ψ⁻¹ : MulChar _ ℂ) (a-b) := by
  rw [kernel_eq]
  congr 1
  simp only [coeff, mul_one, mul_assoc]
  simp only [← mul_sum]
  rw [sum_char χ (fun a => ∑ b : (ZMod n)ˣ, χ⁻¹ b.val *
    (transform ψ (a+b.val) * transform (ψ⁻¹ : MulChar _ ℂ) (a-b.val)))]
  refine sum_congr rfl fun a _ => congrArg (χ a * ·) ?_
  exact sum_char χ⁻¹ (fun b => transform ψ (a+b) * transform (ψ⁻¹ : MulChar _ ℂ) (a-b))

end General

variable {p d : ℕ} [Fact p.Prime] [NeZero (p*d)]

private theorem four (ho : Odd p) (hd : ∃ k : ℕ, d = p ^ (k+1))
    (χ ψ : MulChar (ZMod (p*d)) ℂ) {x y z w : ZMod (p*d)}
    (hx : IsUnit x) (hy : IsUnit y) (hz : IsUnit z) (hw : IsUnit w) :
    ‖kernel χ ψ x y z w‖ ≤ (p*d:ℝ)*(2*d)/((p*d).totient:ℝ)^3 := by
  rw [norm_kernel_units χ ψ x y z w hx hy hz hw, kernel_eq_one, norm_mul, norm_pow,
    norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (higher_sum ho hd χ ψ) (by positivity :
    0 ≤ (((p*d).totient : ℝ)⁻¹)^4)).trans_eq ?_
  have ht : 0 < ((p*d).totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))
  field_simp

private theorem shifted_unit (hd : ∃ k : ℕ, d = p ^ (k+1)) {x y : ZMod (p*d)}
    (hx : ¬ IsUnit x) (hy : IsUnit y) (a b : (ZMod (p*d))ˣ) :
    IsUnit (a.val*x+b.val*y) ∧ IsUnit (a.val*x-b.val*y) := by
  obtain ⟨h₁,h₂⟩ := plus_minus_unit hd (b.isUnit.mul hy)
    (show ¬ IsUnit (a.val*x) by rwa [a.isUnit.mul_left_iff])
  rw [add_comm, ← neg_sub]
  exact ⟨h₁,h₂.neg⟩

private theorem three (hd : ∃ k : ℕ, d = p ^ (k+1))
    (χ ψ : MulChar (ZMod (p*d)) ℂ) {x y z w : ZMod (p*d)}
    (hx : ¬ IsUnit x) (hy : IsUnit y) (hz : IsUnit z) (hw : IsUnit w) :
    ‖kernel χ ψ x y z w‖ ≤ (p*d:ℝ)/((p*d).totient:ℝ)^2 := by
  have h (a b : (ZMod (p*d))ˣ) : ‖coeff χ ψ x y z w a.val b.val‖ ≤ (p*d : ℝ) := by
    obtain ⟨h₁,h₂⟩ := shifted_unit hd hx hy a b
    rw [coeff, norm_mul, norm_mul, norm_mul, mulChar_norm, mulChar_norm, one_mul, one_mul]
    exact_mod_cast transform_unit_product ψ (h₁.mul hz) (h₂.mul hw)
  rw [kernel_eq, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
  have hsum := norm_sum_le_of_le univ fun a _ => norm_sum_le_of_le univ fun b _ => h a b
  simp only [sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul] at hsum
  refine (mul_le_mul_of_nonneg_left hsum (by positivity :
    0 ≤ (((p*d).totient : ℝ)⁻¹)^4)).trans_eq ?_
  have ht : 0 < ((p*d).totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))
  field_simp

private theorem two (hd : ∃ k : ℕ, d = p ^ (k+1))
    (χ ψ : MulChar (ZMod (p*d)) ℂ) {x y z w : ZMod (p*d)}
    (hx : ¬ IsUnit x) (hy : IsUnit y) (hz : ¬ IsUnit z) (hw : IsUnit w) :
    kernel χ ψ x y z w = 0 := by
  rw [kernel_eq]
  suffices h : ∀ a b : (ZMod (p*d))ˣ, coeff χ ψ x y z w a.val b.val = 0 by simp [h]
  intro a b
  obtain ⟨h₁,h₂⟩ := shifted_unit hd hx hy a b
  by_cases hψ : ψ (1+d) = 1
  · have he : ψ⁻¹ (1+d) = 1 := by rw [MulChar.inv_apply_eq_inv', hψ, inv_one]
    rw [coeff, transform_unit_zero hd ψ⁻¹ he (h₂.mul hw), mul_zero]
  · have h₃ : ¬ IsUnit ((a.val*x+b.val*y)*z) := by rwa [h₁.mul_left_iff]
    rw [coeff, transform_nonunit_zero hd ψ hψ h₃, mul_zero, zero_mul]

private def allowance {n : ℕ} [NeZero n] (A B : ℝ) (x y z w : ZMod n) : ℝ :=
  if IsUnit x then
    if IsUnit y then
      if IsUnit z then (if IsUnit w then A else B) else (if IsUnit w then B else 0)
    else if IsUnit z ∧ IsUnit w then B else 0
  else if IsUnit y ∧ IsUnit z ∧ IsUnit w then B else 0

private theorem allowance_left {n : ℕ} [NeZero n] (A B : ℝ) (x y z w : ZMod n) :
    allowance A B x y z w = allowance A B y x z w := by
  by_cases hx : IsUnit x <;> by_cases hy : IsUnit y <;> simp [allowance,hx,hy]

private theorem allowance_right {n : ℕ} [NeZero n] (A B : ℝ) (x y z w : ZMod n) :
    allowance A B x y z w = allowance A B x y w z := by
  by_cases hz : IsUnit z <;> by_cases hw : IsUnit w <;> simp [allowance,hz,hw]

private theorem allowance_bound (ho : Odd p) (hd : ∃ k : ℕ, d = p ^ (k+1))
    (x y z w : ZMod (p*d)) (χ ψ : MulChar (ZMod (p*d)) ℂ)
    (hxy : IsUnit x ∨ IsUnit y) (hzw : IsUnit z ∨ IsUnit w) :
    ‖kernel χ ψ x y z w‖ ≤ allowance ((p*d:ℝ)*(2*d)/((p*d).totient:ℝ)^3)
      ((p*d:ℝ)/((p*d).totient:ℝ)^2) x y z w := by
  suffices h : ∀ (x y z w : ZMod (p*d)) (χ ψ : MulChar (ZMod (p*d)) ℂ),
      IsUnit y → IsUnit w → ‖kernel χ ψ x y z w‖ ≤
        allowance ((p*d:ℝ)*(2*d)/((p*d).totient:ℝ)^3)
          ((p*d:ℝ)/((p*d).totient:ℝ)^2) x y z w by
    rcases hxy with hx|hy <;> rcases hzw with hz|hw
    · rw [norm_kernel_swap_left, norm_kernel_swap_right, allowance_left, allowance_right]
      exact h _ _ _ _ _ _ hx hz
    · rw [norm_kernel_swap_left, allowance_left]
      exact h _ _ _ _ _ _ hx hw
    · rw [norm_kernel_swap_right, allowance_right]
      exact h _ _ _ _ _ _ hy hz
    · exact h _ _ _ _ _ _ hy hw
  intro x y z w χ ψ hy hw
  by_cases hx : IsUnit x <;> by_cases hz : IsUnit z <;> simp only [allowance, hx,hy,hz,hw,
    and_true, true_and, ite_true, ite_false]
  · exact four ho hd χ ψ hx hy hz hw
  · rw [norm_kernel_flip]
    exact three hd ψ χ hz hw hx hy
  · exact three hd χ ψ hx hy hz hw
  · rw [two hd χ ψ hx hy hz hw, norm_zero]

private theorem allowance_sum {n : ℕ} [NeZero n] (A B : ℝ) :
    ∑ x : ZMod n, ∑ y, ∑ z, ∑ w, allowance A B x y z w =
      (n.totient : ℝ)^4*A + 4*((n:ℝ)-n.totient)*n.totient^3*B := by
  let Y (x : ZMod n) : ℝ := if IsUnit x then 1 else 0
  let N (x : ZMod n) : ℝ := if IsUnit x then 0 else 1
  have hY : ∑ x, Y x = (n.totient : ℝ) := by
    simp only [Y, ← sum_filter, sum_const, unit_card, nsmul_eq_mul, mul_one]
  have hN : ∑ x, N x = (n:ℝ) - n.totient := by
    rw [eq_sub_iff_add_eq, ← hY, ← sum_add_distrib]
    have h (x : ZMod n) : N x + Y x = 1 := by by_cases hx : IsUnit x <;> simp [N,Y,hx]
    simp [h,ZMod.card]
  have h (x y z w : ZMod n) : allowance A B x y z w =
      A*Y x*Y y*Y z*Y w + B*N x*Y y*Y z*Y w + B*Y x*N y*Y z*Y w +
      B*Y x*Y y*N z*Y w + B*Y x*Y y*Y z*N w := by
    by_cases hx : IsUnit x <;> by_cases hy : IsUnit y <;> by_cases hz : IsUnit z <;>
      by_cases hw : IsUnit w <;> simp [allowance,Y,N,hx,hy,hz,hw]
  simp only [h, sum_add_distrib, ← mul_sum, ← sum_mul, hY, hN]
  ring

/-- A pointwise majorant, independent of the two multiplicative characters,
for tuples with at least one unit on either side of the reflection. -/
theorem higher_partial (ho : Odd p) (hd : ∃ k : ℕ, d = p ^ (k+1)) :
    ∃ F : ZMod (p*d) → ZMod (p*d) → ZMod (p*d) → ZMod (p*d) → ℝ,
      (∀ x y z w, 0 ≤ F x y z w) ∧
      (∀ x y z w (χ ψ : MulChar (ZMod (p*d)) ℂ),
        (IsUnit x ∨ IsUnit y) → (IsUnit z ∨ IsUnit w) →
        ‖kernel χ ψ x y z w‖ ≤ F x y z w) ∧
      ∑ x, ∑ y, ∑ z, ∑ w, F x y z w ≤ (p*d:ℝ)^3 * (6*(p-1:ℝ)/p^2) := by
  refine ⟨allowance ((p*d:ℝ)*(2*d)/((p*d).totient:ℝ)^3)
      ((p*d:ℝ)/((p*d).totient:ℝ)^2), ?_, allowance_bound ho hd, ?_⟩
  · intro x y z w
    unfold allowance
    split_ifs <;> positivity
  · have he : (p*d).totient + d = p*d := by
      have h := card_filter_add_card_filter_not (s := univ) (fun x : ZMod (p*d) => IsUnit x)
      rw [unit_card, card_univ, ZMod.card] at h
      have h' : #{x : ZMod (p*d) | ¬ IsUnit x} = d := by
        simp only [unit_iff_residue hd, not_not, Ne, residue_card]
      rwa [h'] at h
    have he' : ((p*d).totient : ℝ) + d = p*d := by exact_mod_cast he
    have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    have ht : 0 < ((p*d).totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))
    rw [allowance_sum]
    apply le_of_eq
    push_cast
    field_simp
    rw [eq_sub_of_add_eq he']
    ring

end A36.Mirror
