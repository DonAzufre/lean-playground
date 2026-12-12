module

public import LeanPlayground.A36.Mirror.Average
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-! # Orthogonal decomposition over multiplicative characters -/

@[expose] public noncomputable section

namespace A36.Mirror

open Finset
open scoped ComplexConjugate

variable {n : ℕ} [NeZero n]

private instance enough {k : ℕ} [NeZero k] : HasEnoughRootsOfUnity ℂ k where
  prim := ⟨_, Complex.isPrimitiveRoot_exp _ (NeZero.ne _)⟩
  cyc := inferInstance

theorem chars_cancel (a b : (ZMod n)ˣ) :
    ∑ χ : MulChar (ZMod n) ℂ, χ a.val * χ⁻¹ b.val =
      if a = b then (n.totient : ℂ) else 0 := by
  simp only [MulChar.inv_apply, Ring.inverse_unit, ← map_mul, ← Units.val_mul,
    DirichletCharacter.sum_characters_eq, Units.val_eq_one, mul_inv_eq_one]

/-- Orthogonality in the form used to remove two unit averages. -/
theorem paired_avg (F : (ZMod n)ˣ → (ZMod n)ˣ → ℂ) :
    (∑ χ : MulChar (ZMod n) ℂ, unitAvg fun a => unitAvg fun b =>
        χ a.val * χ⁻¹ b.val * F a b) = unitAvg fun a => F a a := by
  simp_rw [← unitAvg_sum, ← sum_mul, chars_cancel, ite_mul, zero_mul]
  apply unitAvg_congr; intro a
  rw [unitAvg, Fintype.sum_ite_eq, inv_mul_cancel_left₀]
  exact Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos n)).ne'

theorem sum_kernel (x y z w : ZMod n) :
    (∑ χ : MulChar (ZMod n) ℂ, ∑ ψ : MulChar (ZMod n) ℂ, kernel χ ψ x y z w) =
    unitAvg fun u => character (u.val*((x+y)*z+(x-y)*w)) := by
  have h (a b : (ZMod n)ˣ) (v : ℂ) :
      (∑ ψ : MulChar (ZMod n) ℂ, unitAvg fun c => unitAvg fun d =>
        v * ψ c.val * ψ⁻¹ d.val *
          character ((a.val*x+b.val*y)*(c.val*z)+(a.val*x-b.val*y)*(d.val*w))) =
      v * unitAvg (fun c : (ZMod n)ˣ =>
        character ((a.val*x+b.val*y)*(c.val*z)+(a.val*x-b.val*y)*(c.val*w))) := by
    rw [← paired_avg (fun c d : (ZMod n)ˣ =>
        character ((a.val*x+b.val*y)*(c.val*z)+(a.val*x-b.val*y)*(d.val*w))), mul_sum]
    apply sum_congr rfl; intro ψ _
    rw [← mul_unitAvg]
    apply unitAvg_congr; intro c
    rw [← mul_unitAvg]
    apply unitAvg_congr; intro d
    ring
  have hp (χ : MulChar (ZMod n) ℂ) :
      (∑ ψ : MulChar (ZMod n) ℂ, kernel χ ψ x y z w) =
      unitAvg fun a => unitAvg fun b =>
        χ a.val * χ⁻¹ b.val * unitAvg fun c : (ZMod n)ˣ =>
        character ((a.val*x+b.val*y)*(c.val*z)+(a.val*x-b.val*y)*(c.val*w)) := by
    unfold kernel
    rw [← unitAvg_sum]
    apply unitAvg_congr; intro a
    rw [← unitAvg_sum]
    apply unitAvg_congr; intro b
    exact h a b _
  simp_rw [hp]
  rw [paired_avg, ← unitAvg_const (n := n)
    (unitAvg fun u : (ZMod n)ˣ => character (u.val*((x+y)*z+(x-y)*w)))]
  apply unitAvg_congr; intro a
  rw [← unitAvg_shift a (fun u => character (u.val*((x+y)*z+(x-y)*w)))]
  apply unitAvg_congr; intro c
  rw [Units.val_mul]
  congr 1
  ring

/-- Project a function to a character of the group of units acting by dilation. -/
def proj (χ : MulChar (ZMod n) ℂ) (f : ZMod n → ℂ) (x : ZMod n) : ℂ :=
  unitAvg fun u => χ u.val * f (u.val*x)

theorem proj_norm (f : ZMod n → ℂ) (x : ZMod n) :
    ∑ χ : MulChar (ZMod n) ℂ, ‖proj χ f x‖^2 =
    (n.totient:ℝ)⁻¹ * ∑ u : (ZMod n)ˣ, ‖f (u.val*x)‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  change _ = unitAvg (fun u => f (u.val*x) * conj (f (u.val*x)))
  rw [← paired_avg (fun a b : (ZMod n)ˣ => f (a.val*x) * conj (f (b.val*x)))]
  apply sum_congr rfl; intro χ _
  have hc (g : (ZMod n)ˣ → ℂ) : conj (unitAvg g) = unitAvg (fun u => conj (g u)) := by
    simp [unitAvg]
  unfold proj
  rw [hc, ← unitAvg_mul]
  apply unitAvg_congr; intro a
  rw [← mul_unitAvg]
  apply unitAvg_congr; intro b
  rw [map_mul, show conj (χ b.val) = χ⁻¹ b.val from MulChar.star_apply' χ _]
  ring

theorem proj_le (f : ZMod n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (x : ZMod n) :
    ∑ χ : MulChar (ZMod n) ℂ, ‖proj χ f x‖^2 ≤ 1 := by
  rw [proj_norm, inv_mul_le_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos n)))]
  simpa only [sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun (u : (ZMod n)ˣ) _ =>
      show ‖f (u.val*x)‖^2 ≤ (1 : ℝ) from by
        simpa using pow_le_pow_left₀ (norm_nonneg _) (hf (u.val*x)) 2)

set_option maxHeartbeats 600000 in
theorem kernel_scaled (χ ψ : MulChar (ZMod n) ℂ) (x y z w : ZMod n)
    (i j k l : (ZMod n)ˣ) :
    χ i.val * χ⁻¹ j.val * ψ k.val * ψ⁻¹ l.val *
      kernel χ ψ (i.val*x) (j.val*y) (k.val*z) (l.val*w) = kernel χ ψ x y z w := by
  let F := fun (a b c d : (ZMod n)ˣ) =>
    χ a.val * χ⁻¹ b.val * ψ c.val * ψ⁻¹ d.val *
      character ((a.val*x+b.val*y)*(c.val*z)+(a.val*x-b.val*y)*(d.val*w))
  change _ = unitAvg fun a => unitAvg fun b => unitAvg fun c => unitAvg fun d => F a b c d
  simp only [kernel, ← mul_unitAvg]
  rw [← unitAvg_shift i (fun a => unitAvg fun b => unitAvg fun c => unitAvg fun d => F a b c d)]
  apply unitAvg_congr; intro a
  rw [← unitAvg_shift j (fun b => unitAvg fun c => unitAvg fun d => F (i*a) b c d)]
  apply unitAvg_congr; intro b
  rw [← unitAvg_shift k (fun c => unitAvg fun d => F (i*a) (j*b) c d)]
  apply unitAvg_congr; intro c
  rw [← unitAvg_shift l (F (i*a) (j*b) (k*c))]
  apply unitAvg_congr; intro d
  simp only [F, Units.val_mul, map_mul χ, map_mul (χ⁻¹), map_mul ψ, map_mul (ψ⁻¹)]
  rw [mul_comm i.val a.val, mul_comm j.val b.val, mul_comm k.val c.val, mul_comm l.val d.val,
    mul_assoc a.val, mul_assoc b.val, mul_assoc c.val, mul_assoc d.val]
  ring

private theorem avg_mul_quad (f g h j : (ZMod n)ˣ → ℂ) (t : ℂ) :
    unitAvg f * unitAvg g * unitAvg h * unitAvg j * t =
      unitAvg fun a => unitAvg fun b => unitAvg fun c => unitAvg fun d =>
        f a * g b * h c * j d * t := by
  simp only [unitAvg_mul, mul_unitAvg]

set_option maxHeartbeats 800000 in
theorem proj_quad (χ ψ : MulChar (ZMod n) ℂ) (f g h j : ZMod n → ℂ) :
    (∑ x, ∑ y, ∑ z, ∑ w, proj χ⁻¹ f x * proj χ g y * proj ψ⁻¹ h z * proj ψ j w *
      kernel χ ψ x y z w) =
    ∑ x, ∑ y, ∑ z, ∑ w, f x * g y * h z * j w * kernel χ ψ x y z w := by
  simp only [proj, avg_mul_quad, ← unitAvg_sum]
  rw [← unitAvg_const (n := n) (∑ x, ∑ y, ∑ z, ∑ w, f x * g y * h z * j w *
    kernel χ ψ x y z w)]
  apply unitAvg_congr; intro a
  refine (unitAvg_congr (g := fun _ : (ZMod n)ˣ => ∑ x, ∑ y, ∑ z, ∑ w, f x * g y * h z * j w * kernel χ ψ x y z w) ?_).trans (unitAvg_const _); intro b
  refine (unitAvg_congr (g := fun _ : (ZMod n)ˣ => ∑ x, ∑ y, ∑ z, ∑ w, f x * g y * h z * j w * kernel χ ψ x y z w) ?_).trans (unitAvg_const _); intro c
  refine (unitAvg_congr (g := fun _ : (ZMod n)ˣ => ∑ x, ∑ y, ∑ z, ∑ w, f x * g y * h z * j w * kernel χ ψ x y z w) ?_).trans (unitAvg_const _); intro d
  refine Fintype.sum_equiv (Units.mulLeft a) _ _ fun x =>
    Fintype.sum_equiv (Units.mulLeft b) _ _ fun y =>
    Fintype.sum_equiv (Units.mulLeft c) _ _ fun z =>
    Fintype.sum_equiv (Units.mulLeft d) _ _ fun w => ?_
  rw [← kernel_scaled χ ψ x y z w a b c d]
  simp only [Units.mulLeft_apply]
  calc
    _ = (χ a.val * χ⁻¹ a.val) * (χ b.val * χ⁻¹ b.val) * (ψ c.val * ψ⁻¹ c.val) *
        (ψ d.val * ψ⁻¹ d.val) * (f (a.val*x) * g (b.val*y) * h (c.val*z) * j (d.val*w) *
          kernel χ ψ (a.val*x) (b.val*y) (c.val*z) (d.val*w)) := by ring
    _ = _ := by rw [mulChar_cancel, mulChar_cancel, mulChar_cancel, mulChar_cancel]; simp

end A36.Mirror
