module

public import LeanPlayground.A36.Mirror.Projection
public import LeanPlayground.A36.Mirror.Symmetry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two successive weighted arithmetic-mean bounds for the kernel -/

@[expose] public noncomputable section

namespace A36.Mirror

open Finset

variable {n : ℕ} [NeZero n]

private theorem reorder {R : Type} [AddCommMonoid R]
    (F : MulChar (ZMod n) ℂ → MulChar (ZMod n) ℂ →
      ZMod n → ZMod n → ZMod n → ZMod n → R) :
    (∑ a, ∑ b, ∑ x, ∑ y, ∑ z, ∑ w, F a b x y z w) =
    ∑ x, ∑ a, ∑ z, ∑ b, ∑ y, ∑ w, F a b x y z w := by
  simp_rw [show ∀ x, (∑ a, ∑ z, ∑ b, ∑ y, ∑ w, F a b x y z w) =
    ∑ a, ∑ b, ∑ y, ∑ z, ∑ w, F a b x y z w from fun x => by
      apply sum_congr rfl; intro a _
      rw [sum_comm]
      apply sum_congr rfl; intro b _
      rw [sum_comm]]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl; intro a _
  rw [sum_comm]

private theorem weighted_le {s t x y : ℝ} (hs : 0 < s) (ht : 0 < t) :
    2*x*y ≤ x^2*(s/t)+y^2*(t/s) := by
  field_simp
  nlinarith [sq_nonneg (x*s-y*t)]

private theorem first_step (A B : MulChar (ZMod n) ℂ → ZMod n → ℝ)
    (hB : ∀ χ x, 0 ≤ B χ x) :
    (∑ χ, ∑ ψ, ∑ x, ∑ y, ∑ z, ∑ w, A χ⁻¹ x * A χ y * B ψ⁻¹ z * B ψ w *
      ‖kernel χ ψ x y z w‖) ≤
    ∑ χ, ∑ ψ, ∑ x, ∑ y, ∑ z, ∑ w, (A χ⁻¹ x)^2 * B ψ⁻¹ z * B ψ w *
      ‖kernel χ ψ x y z w‖ := by
  have swap : (∑ χ, ∑ ψ, ∑ x, ∑ y, ∑ z, ∑ w, (A χ y)^2 * B ψ⁻¹ z * B ψ w *
      ‖kernel χ ψ x y z w‖) =
      ∑ χ, ∑ ψ, ∑ x, ∑ y, ∑ z, ∑ w, (A χ⁻¹ x)^2 * B ψ⁻¹ z * B ψ w *
        ‖kernel χ ψ x y z w‖ := by
    refine Fintype.sum_equiv (Equiv.inv _) _ _ fun χ => ?_
    apply sum_congr rfl; intro ψ _
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ =>
      sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
    simp only [Equiv.inv_apply, inv_inv]
    rw [norm_kernel_swap_left]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2 by norm_num)
  conv_lhs => rw [two_mul]
  conv_rhs =>
    rw [two_mul]
    rhs
    rw [← swap]
  simp only [← sum_add_distrib]
  refine sum_le_sum fun χ _ => sum_le_sum fun ψ _ => sum_le_sum fun x _ =>
    sum_le_sum fun y _ => sum_le_sum fun z _ => sum_le_sum fun w _ => ?_
  simp only [← add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (A χ⁻¹ x - A χ y)]) (hB _ _))
    (hB _ _)) (norm_nonneg _)

private theorem second_step (A B h : MulChar (ZMod n) ℂ → ZMod n → ℝ)
    (hh : ∀ χ z, 0 < h χ z) :
    (∑ χ, ∑ ψ, ∑ x, ∑ y, ∑ z, ∑ w, (A χ⁻¹ x)^2 * B ψ⁻¹ z * B ψ w *
      ‖kernel χ ψ x y z w‖) ≤
    ∑ χ, ∑ ψ, ∑ x, ∑ y, ∑ z, ∑ w, (A χ⁻¹ x)^2 *
      ((B ψ⁻¹ z)^2 * (‖kernel χ ψ x y z w‖ * (h χ w / h χ z))) := by
  have swap : (∑ χ, ∑ ψ, ∑ x, ∑ y, ∑ z, ∑ w, (A χ⁻¹ x)^2 *
      ((B ψ w)^2 * (‖kernel χ ψ x y z w‖ * (h χ z / h χ w)))) =
      ∑ χ, ∑ ψ, ∑ x, ∑ y, ∑ z, ∑ w, (A χ⁻¹ x)^2 *
      ((B ψ⁻¹ z)^2 * (‖kernel χ ψ x y z w‖ * (h χ w / h χ z))) := by
    apply sum_congr rfl; intro χ _
    refine Fintype.sum_equiv (Equiv.inv _) _ _ fun ψ =>
      sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun w _ => sum_congr rfl fun z _ => ?_
    simp only [Equiv.inv_apply, inv_inv]
    rw [norm_kernel_swap_right]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2 by norm_num)
  conv_rhs =>
    rw [two_mul]
    rhs
    rw [← swap]
  simp only [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun χ _ => sum_le_sum fun ψ _ => sum_le_sum fun x _ =>
    sum_le_sum fun y _ => sum_le_sum fun z _ => sum_le_sum fun w _ => ?_
  convert mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (weighted_le (x := B ψ⁻¹ z) (y := B ψ w) (hh χ w) (hh χ z))
      (norm_nonneg (kernel χ ψ x y z w))) (sq_nonneg (A χ⁻¹ x)) using 1 <;> ring

private theorem average_le {α : Type} [Fintype α] [Group α]
    (a f : α → ℝ) {D : ℝ} (ha : ∑ i, (a i)^2 ≤ 1) (hD : 0 ≤ D) (hf : ∀ i, f i ≤ D) :
    (∑ i, (a i⁻¹)^2 * f i) ≤ D := by
  calc
    _ ≤ ∑ i, (a i⁻¹)^2 * D :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (sq_nonneg _)
    _ ≤ D := by
      rw [← sum_mul, Fintype.sum_equiv (Equiv.inv α) (fun i => (a i⁻¹)^2) (fun i => a i ^ 2) (fun _ => rfl)]
      exact mul_le_of_le_one_left hD ha

set_option maxHeartbeats 600000 in
/-- A tensor product of row estimates controls the four projected functions. -/
theorem Cert.weighted {C : ℝ} (hc : Cert n C)
    (A B : MulChar (ZMod n) ℂ → ZMod n → ℝ)
    (ha : ∀ x, ∑ χ, A χ x ^ 2 ≤ 1) (hb : ∀ z, ∑ ψ, B ψ z ^ 2 ≤ 1)
    (hB : ∀ χ x, 0 ≤ B χ x) :
    (∑ χ, ∑ ψ, ∑ x, ∑ y, ∑ z, ∑ w, A χ⁻¹ x * A χ y * B ψ⁻¹ z * B ψ w *
      ‖kernel χ ψ x y z w‖) ≤ (n:ℝ)^3 * C := by
  obtain ⟨h,D,E,hh,hD,hE,hC⟩ := hc
  have hd0 (x χ z) : 0 ≤ D x χ z :=
    le_trans (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (norm_nonneg _) (div_nonneg (hh _ _).le (hh _ _).le)) (hD x χ z 1)
  have he0 (x) : 0 ≤ E x :=
    (sum_nonneg fun z _ => hd0 x 1 z).trans (hE x 1)
  apply (first_step A B hB).trans
  apply (second_step A B h hh).trans
  rw [reorder]
  simp only [← mul_sum]
  refine le_trans (sum_le_sum fun x _ => ?_) hC
  apply average_le (fun χ => A χ x) _ (ha x) (he0 x); intro χ
  refine le_trans (sum_le_sum fun z _ => ?_) (hE x χ)
  exact average_le (fun ψ => B ψ z) _ (hb z) (hd0 x χ z) (hD x χ z)

end A36.Mirror
