module

public import LeanPlayground.A36.Mirror.Basic

/-! # Elementary operations on the uniform unit average -/

@[expose] public noncomputable section

namespace A36.Mirror

open Finset

variable {m n : ℕ} [NeZero m] [NeZero n]

theorem unitAvg_congr {f g : (ZMod n)ˣ → ℂ} (h : ∀ u, f u = g u) :
    unitAvg f = unitAvg g := congrArg unitAvg (funext h)

theorem unitAvg_const (c : ℂ) : unitAvg (fun _ : (ZMod n)ˣ => c) = c := by
  have hn := Nat.cast_ne_zero (R := ℂ) |>.mpr
    (Nat.totient_pos.mpr (NeZero.pos n)).ne'
  simp only [unitAvg, sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul,
    inv_mul_cancel_left₀ hn]

theorem unitAvg_mul (f : (ZMod n)ˣ → ℂ) (c : ℂ) :
    unitAvg (fun u => f u * c) = unitAvg f * c := by
  rw [unitAvg, unitAvg, ← sum_mul, mul_assoc]

theorem mul_unitAvg (c : ℂ) (f : (ZMod n)ˣ → ℂ) :
    unitAvg (fun u => c * f u) = c * unitAvg f := by
  rw [unitAvg, unitAvg, ← mul_sum, mul_left_comm]

theorem unitAvg_sum {ι : Type*} [Fintype ι] (f : (ZMod n)ˣ → ι → ℂ) :
    unitAvg (fun u => ∑ i, f u i) = ∑ i, unitAvg fun u => f u i := by
  simp only [unitAvg, ← mul_sum]
  rw [sum_comm]

theorem unitAvg_comm (f : (ZMod n)ˣ → (ZMod m)ˣ → ℂ) :
    (unitAvg fun u => unitAvg fun v => f u v) =
    (unitAvg fun v => unitAvg fun u => f u v) := by
  simp only [unitAvg, ← mul_sum]
  rw [sum_comm, mul_left_comm]

theorem unitAvg_equiv (e : Equiv.Perm (ZMod n)ˣ) (f : (ZMod n)ˣ → ℂ) :
    unitAvg (fun u => f (e u)) = unitAvg f := by
  rw [unitAvg, unitAvg, Equiv.sum_comp e]

theorem unitAvg_shift (v : (ZMod n)ˣ) (f : (ZMod n)ˣ → ℂ) :
    unitAvg (fun u => f (v*u)) = unitAvg f :=
  unitAvg_equiv (Equiv.mulLeft v) f

/-- A surjective group homomorphism sends the uniform average to the uniform average. -/
theorem unitAvg_surjective (e : (ZMod n)ˣ →* (ZMod m)ˣ) (he : Function.Surjective e)
    (f : (ZMod m)ˣ → ℂ) : unitAvg (fun u => f (e u)) = unitAvg f := by
  have h (v : (ZMod m)ˣ) : unitAvg (fun u => f (e u * v)) = unitAvg (fun u => f (e u)) := by
    obtain ⟨w, rfl⟩ := he v
    simp_rw [← map_mul, mul_comm _ w]
    exact unitAvg_shift w (fun u => f (e u))
  have hx := unitAvg_comm (fun (u : (ZMod n)ˣ) (v : (ZMod m)ˣ) => f (e u * v))
  simp only [unitAvg_shift, h, unitAvg_const] at hx
  exact hx.symm

theorem mulChar_norm (χ : MulChar (ZMod n) ℂ) (u : (ZMod n)ˣ) :
    ‖χ u.val‖ = 1 := Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity u)

omit [NeZero n] in
theorem mulChar_cancel (χ : MulChar (ZMod n) ℂ) (u : (ZMod n)ˣ) :
    χ u.val * χ⁻¹ u.val = 1 := by
  rw [MulChar.inv_apply_eq_inv', mul_inv_cancel₀]
  exact MulChar.apply_ne_zero_iff.mpr u.isUnit

end A36.Mirror
