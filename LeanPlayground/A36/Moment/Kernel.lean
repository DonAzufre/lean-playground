module

public import LeanPlayground.A36.Flags.OrbitEnergy
import Mathlib.Tactic.Ring

/-! # Real kernels on symmetric Fourier supports -/

@[expose] public noncomputable section

namespace A36.Moment

open Finset ThreePrime Flags
open scoped ComplexConjugate

variable {n : ℕ} [NeZero n]

/-- Even supports have real Fourier coefficients. -/
def coeff (T : Finset (ZMod n)) (h : ZMod n) : ℝ :=
  (∑ k ∈ T, character (k*h)).re

def first (S T : Finset (ZMod n)) : ℝ := ∑ x ∈ S, coeff T (2*x)

def reflected (S T : Finset (ZMod n)) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, coeff T (x+y) * coeff T (x-y)

def main (S T : Finset (ZMod n)) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, ‖∑ k ∈ T, character (k*(x-y))‖ ^ 2

omit [NeZero n] in
theorem sum_neg {R : Type*} [AddCommMonoid R] {S : Finset (ZMod n)}
    (hS : ∀ x, -x ∈ S ↔ x ∈ S) (f : ZMod n → R) :
    ∑ x ∈ S, f (-x) = ∑ x ∈ S, f x :=
  sum_equiv (Equiv.neg _) (fun x => (hS x).symm) fun _ _ => rfl

theorem symm_twist {T : Finset (ZMod n)} (hT : ∀ x, -x ∈ T ↔ x ∈ T)
    (u : (ZMod n)ˣ) : ∀ x, -x ∈ twist u T ↔ x ∈ twist u T := by
  intro x
  simp [twist, mul_neg, hT]

theorem cast_coeff {T : Finset (ZMod n)} (hT : ∀ x, -x ∈ T ↔ x ∈ T)
    (h : ZMod n) : (coeff T h : ℂ) = ∑ k ∈ T, character (k*h) := by
  have hc : conj (∑ k ∈ T, character (k*h)) = ∑ k ∈ T, character (k*h) := by
    simpa only [map_sum, ← AddChar.map_neg_eq_conj, neg_mul] using
      sum_neg hT (fun k => character (k*h))
  exact Complex.conj_eq_iff_re.mp hc

theorem coeff_zero (T : Finset (ZMod n)) : coeff T 0 = T.card := by
  simp [coeff]

theorem coeff_neg (T : Finset (ZMod n)) (h : ZMod n) : coeff T (-h) = coeff T h := by
  simp [coeff, mul_neg, AddChar.map_neg_eq_conj, ← map_sum]

theorem coeff_sq {T : Finset (ZMod n)} (hT : ∀ x, -x ∈ T ↔ x ∈ T)
    (h : ZMod n) : coeff T h ^ 2 = ‖∑ k ∈ T, character (k*h)‖ ^ 2 := by
  rw [← cast_coeff hT, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem coeff_twist {T : Finset (ZMod n)} (hT : ∀ x, -x ∈ T ↔ x ∈ T)
    (u : (ZMod n)ˣ) (h : ZMod n) :
    (coeff (twist u⁻¹ T) h : ℂ) = ∑ k ∈ T, character (u.val*(h*k)) := by
  rw [cast_coeff (symm_twist hT _)]
  symm
  let e : Equiv.Perm (ZMod n) :=
    ⟨fun k => u.val*k, fun k => (u⁻¹).val*k, fun k => by simp [← mul_assoc],
      fun k => by simp [← mul_assoc]⟩
  refine sum_equiv e ?_ ?_
  · intro x
    simp [e, twist, ← mul_assoc]
  · intro k _
    simp [e, mul_assoc, mul_comm h]

omit [NeZero n] in
theorem double_injective (ho : Odd n) :
    Function.Injective (fun x : ZMod n => 2*x) := by
  have ht : IsUnit (2 : ZMod n) := by
    simpa using (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_left.mpr ho)
  exact fun _ _ h => ht.mul_left_cancel h

end A36.Moment
