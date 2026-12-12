module

public import LeanPlayground.A36.Mirror.Average

/-! # Symmetries of the reflected kernel under exchanges and unit rescaling -/

@[expose] public noncomputable section

namespace A36.Mirror

variable {n : ℕ} [NeZero n]

theorem kernel_flip (χ ψ : MulChar (ZMod n) ℂ) (x y z w : ZMod n) :
    kernel χ ψ x y z w = kernel ψ χ z w x y := by
  unfold kernel
  have h (F : (ZMod n)ˣ → (ZMod n)ˣ → (ZMod n)ˣ → (ZMod n)ˣ → ℂ) :
      (unitAvg fun a => unitAvg fun b => unitAvg fun c => unitAvg fun d => F a b c d) =
      (unitAvg fun c => unitAvg fun d => unitAvg fun a => unitAvg fun b => F a b c d) := by
    calc
      _ = unitAvg fun a => unitAvg fun c => unitAvg fun b => unitAvg fun d => F a b c d :=
        unitAvg_congr fun _ => unitAvg_comm _
      _ = unitAvg fun c => unitAvg fun a => unitAvg fun b => unitAvg fun d => F a b c d :=
        unitAvg_comm _
      _ = unitAvg fun c => unitAvg fun a => unitAvg fun d => unitAvg fun b => F a b c d :=
        unitAvg_congr fun _ => unitAvg_congr fun _ => unitAvg_comm _
      _ = _ := unitAvg_congr fun _ => unitAvg_comm _
  rw [h]
  refine unitAvg_congr fun c => unitAvg_congr fun d =>
    unitAvg_congr fun a => unitAvg_congr fun b => ?_
  rw [show (c.val*z + d.val*w)*(a.val*x) + (c.val*z - d.val*w)*(b.val*y) =
      (a.val*x + b.val*y)*(c.val*z) + (a.val*x - b.val*y)*(d.val*w) by ring]
  ring

theorem norm_kernel_flip (χ ψ : MulChar (ZMod n) ℂ) (x y z w : ZMod n) :
    ‖kernel χ ψ x y z w‖ = ‖kernel ψ χ z w x y‖ :=
  congrArg norm (kernel_flip χ ψ x y z w)

theorem norm_kernel_swap_left (χ ψ : MulChar (ZMod n) ℂ) (x y z w : ZMod n) :
    ‖kernel χ ψ x y z w‖ = ‖kernel χ⁻¹ ψ y x z w‖ := by
  have he : ψ⁻¹ (-1) * kernel χ ψ x y z w = kernel χ⁻¹ ψ y x z w := by
    unfold kernel
    rw [unitAvg_comm]
    simp only [inv_inv, ← mul_unitAvg]
    refine unitAvg_congr fun b => unitAvg_congr fun a => unitAvg_congr fun c => ?_
    rw [← unitAvg_shift (-1 : (ZMod n)ˣ) (fun d =>
      χ⁻¹ b.val * χ a.val * ψ c.val * ψ⁻¹ d.val *
      character ((b.val*y + a.val*x)*(c.val*z) + (b.val*y - a.val*x)*(d.val*w)))]
    refine unitAvg_congr fun d => ?_
    simp only [Units.val_mul, Units.val_neg, Units.val_one, map_mul (ψ⁻¹)]
    rw [show (b.val*y + a.val*x)*(c.val*z) + (b.val*y - a.val*x)*(-1*d.val*w) =
        (a.val*x + b.val*y)*(c.val*z) + (a.val*x - b.val*y)*(d.val*w) by ring]
    ring
  rw [← he, norm_mul, show ‖ψ⁻¹ (-1)‖ = 1 from mulChar_norm ψ⁻¹ (-1), one_mul]

theorem norm_kernel_swap_right (χ ψ : MulChar (ZMod n) ℂ) (x y z w : ZMod n) :
    ‖kernel χ ψ x y z w‖ = ‖kernel χ ψ⁻¹ x y w z‖ := by
  rw [norm_kernel_flip, norm_kernel_swap_left, norm_kernel_flip]

theorem norm_kernel_units (χ ψ : MulChar (ZMod n) ℂ) (x y z w : ZMod n)
    (hx : IsUnit x) (hy : IsUnit y) (hz : IsUnit z) (hw : IsUnit w) :
    ‖kernel χ ψ x y z w‖ = ‖kernel χ ψ 1 1 1 1‖ := by
  have he : (χ x * χ⁻¹ y * ψ z * ψ⁻¹ w) * kernel χ ψ x y z w =
      kernel χ ψ 1 1 1 1 := by
    let F := fun (a b c d : (ZMod n)ˣ) =>
      χ a.val * χ⁻¹ b.val * ψ c.val * ψ⁻¹ d.val *
        character ((a.val*1 + b.val*1)*(c.val*1) + (a.val*1 - b.val*1)*(d.val*1))
    change _ = unitAvg fun a => unitAvg fun b => unitAvg fun c => unitAvg fun d => F a b c d
    unfold kernel
    simp only [← mul_unitAvg]
    rw [← unitAvg_shift hx.unit (fun a => unitAvg fun b => unitAvg fun c =>
      unitAvg fun d => F a b c d)]
    refine unitAvg_congr fun a => ?_
    rw [← unitAvg_shift hy.unit (fun b => unitAvg fun c => unitAvg fun d => F (hx.unit*a) b c d)]
    refine unitAvg_congr fun b => ?_
    rw [← unitAvg_shift hz.unit (fun c => unitAvg fun d => F (hx.unit*a) (hy.unit*b) c d)]
    refine unitAvg_congr fun c => ?_
    rw [← unitAvg_shift hw.unit (F (hx.unit*a) (hy.unit*b) (hz.unit*c))]
    refine unitAvg_congr fun d => ?_
    simp only [F, Units.val_mul, IsUnit.unit_spec, map_mul χ, map_mul (χ⁻¹), map_mul ψ,
      map_mul (ψ⁻¹), mul_one, mul_comm x, mul_comm y, mul_comm z, mul_comm w]
    ring
  rw [← he, norm_mul, norm_mul, norm_mul, norm_mul,
    show ‖χ x‖ = 1 from mulChar_norm χ hx.unit,
    show ‖χ⁻¹ y‖ = 1 from mulChar_norm χ⁻¹ hy.unit,
    show ‖ψ z‖ = 1 from mulChar_norm ψ hz.unit,
    show ‖ψ⁻¹ w‖ = 1 from mulChar_norm ψ⁻¹ hw.unit]
  simp

end A36.Mirror
