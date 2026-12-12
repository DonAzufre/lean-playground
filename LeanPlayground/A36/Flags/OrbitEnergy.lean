module

public import LeanPlayground.A36.Flags.Orbit
public import LeanPlayground.A36.Flags.Trace
import Mathlib.Tactic.Linarith

/-!
# Averaging the off-diagonal energy

At a nonzero displacement the unit orbit meets the spatial support
at most half the time. After summation, Parseval accounts for the
energy of the Fourier kernel away from the diagonal.
-/

@[expose] public noncomputable section

namespace A36.Flags

open Finset ThreePrime

variable {n : ℕ} [NeZero n]

def twist (u : (ZMod n)ˣ) (T : Finset (ZMod n)) : Finset (ZMod n) :=
  univ.filter fun j => u.val*j ∈ T

private def dilation (u : (ZMod n)ˣ) : Equiv.Perm (ZMod n) where
  toFun x := u.val * x
  invFun x := (u⁻¹).val * x
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]

private theorem twist_sum {R : Type} [AddCommMonoid R] (u : (ZMod n)ˣ)
    (T : Finset (ZMod n)) (f : ZMod n → R) :
    ∑ j ∈ twist u T, f (u.val*j) = ∑ j ∈ T, f j := by
  rw [twist, sum_filter]
  refine (Fintype.sum_equiv (dilation u) _
    (fun j => if j ∈ T then f j else 0) (fun _ => rfl)).trans ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

theorem card_twist (u : (ZMod n)ˣ) (T : Finset (ZMod n)) :
    (twist u T).card = T.card := by
  simpa using twist_sum u T (fun _ => (1 : ℕ))

private def powerAt (T : Finset (ZMod n)) (h : ZMod n) : ℝ :=
  ‖∑ k ∈ T, character (k*h)‖ ^ 2

private theorem off_diagonal (T : Finset (ZMod n)) :
    ∑ h : ZMod n, (if h = 0 then 0 else powerAt T h) =
      (n : ℝ) * T.card - (T.card : ℝ)^2 := by
  let v : EuclideanSpace ℂ (ZMod n) := WithLp.toLp 2 fun x => if x ∈ T then 1 else 0
  have hv : ‖v‖^2 = (T.card : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [v, apply_ite, ite_pow]
  have ht (h) : ‖transform v h‖^2 = powerAt T h := by
    simp [transform, v, powerAt, ite_mul, mul_comm h]
  have hz : powerAt T 0 = (T.card : ℝ)^2 := by simp [powerAt]
  have hp := parseval v
  simp_rw [ht, hv] at hp
  rw [← hp, ← hz, ← sum_ite_eq' univ 0 (fun j => powerAt T j) |>.trans (ite_eq_left (mem_univ _)),
    ← sum_sub_distrib]
  exact sum_congr rfl fun h _ => by split <;> simp

private theorem row_shift (S T : Finset (ZMod n)) (u : (ZMod n)ˣ) (y : ZMod n) :
    (∑ x ∈ S, if x = y then 0 else powerAt (twist u T) (x-y)) =
    ∑ h : ZMod n, if y + u.val*h ∈ S then
      (if h = 0 then 0 else powerAt T h) else 0 := by
  rw [← univ_inter S, ← filter_mem_eq_inter, sum_filter]
  symm
  refine Fintype.sum_equiv ((dilation u).trans (Equiv.addLeft y)) _ _ fun h => ?_
  have he : y + u.val * h = y ↔ h = 0 := by
    rw [add_eq_left]
    exact ⟨fun h' => u.isUnit.mul_left_cancel (h'.trans (mul_zero _).symm),
      fun h' => by rw [h', mul_zero]⟩
  have ht : powerAt (twist u T) (u.val*h) = powerAt T h := by
    unfold powerAt
    simp_rw [show ∀ k, k * (u.val*h) = u.val*k*h from fun k => by ring]
    rw [twist_sum u T (fun j => character (j*h))]
  change _ = if y + u.val*h ∈ S then
    (if y + u.val*h = y then 0 else powerAt (twist u T) (y + u.val*h-y)) else 0
  simp only [he, add_sub_cancel_left, ht, mem_filter, mem_univ, true_and]

theorem orbit_energy (ho : Odd n) (S T : Finset (ZMod n))
    (hS : ∀ (p d : ℕ) [NeZero p], 1 < p → d * p = n → ∀ i : ZMod n,
      2 * #{j : ZMod p | i + (d : ZMod n) * (j.val : ZMod n) ∈ S} ≤ p) :
    2 * (∑ u : (ZMod n)ˣ, ∑ x ∈ S, ∑ y ∈ S,
      if x = y then (0:ℝ) else ‖∑ k ∈ twist u T, character (k*(x-y))‖ ^ 2) ≤
      n.totient * (S.card : ℝ) * ((n:ℝ) * T.card - (T.card:ℝ)^2) := by
  have hr (y : ZMod n) : 2 * (∑ u : (ZMod n)ˣ, ∑ x ∈ S,
      if x = y then 0 else powerAt (twist u T) (x-y)) ≤
      n.totient * ((n:ℝ) * T.card - (T.card:ℝ)^2) := by
    simp_rw [row_shift]
    rw [sum_comm, ← off_diagonal, mul_sum, mul_sum]
    refine sum_le_sum fun h _ => ?_
    by_cases hh : h = 0
    · simp [hh]
    simp only [ite_eq_right hh, ← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast orbit_of_sparse ho hS y h hh
  have he := sum_le_sum (s := S) fun y _ => hr y
  rw [← mul_sum, sum_comm, sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm (S.card : ℝ)] at he
  refine le_trans (le_of_eq ?_) he
  exact congrArg (fun a : ℝ => 2 * a) (sum_congr rfl fun u _ => sum_comm)

end A36.Flags
