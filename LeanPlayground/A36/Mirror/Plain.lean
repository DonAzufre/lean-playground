module

public import LeanPlayground.A36.Mirror.Weighted
public import LeanPlayground.A36.Flags.Trace
import Mathlib.Tactic.Positivity

/-! # An unweighted estimate for the remaining Fourier variables -/

@[expose] public noncomputable section

namespace A36.Mirror

open Finset ThreePrime

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- Root mean square, using the uniform measure. -/
def rms (f : ZMod m → ℂ) : ℝ := Real.sqrt ((m:ℝ)⁻¹ * ∑ x, ‖f x‖^2)

theorem rms_nonneg (f : ZMod m → ℂ) : 0 ≤ rms f := Real.sqrt_nonneg _

theorem rms_sq (f : ZMod m → ℂ) : rms f ^ 2 = (m:ℝ)⁻¹ * ∑ x, ‖f x‖^2 :=
  Real.sq_sqrt (by positivity)

theorem rms_proj_le (f : ZMod n → ZMod m → ℂ) (hf : ∀ x u, ‖f x u‖ ≤ 1) (x : ZMod n) :
    (∑ χ, rms (fun u => proj χ (fun a => f a u) x)^2) ≤ 1 := by
  simp only [rms_sq, ← mul_sum]
  rw [sum_comm, inv_mul_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos _))]
  simpa only [sum_const, card_univ, ZMod.card, nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun u _ => proj_le (fun a => f a u) (fun a => hf a u) x)

/-- The two factors of the frequency pair are independently parametrized. -/
private def shear (ho : Odd m) (v : (ZMod m)ˣ) :
    Equiv.Perm (ZMod m × ZMod m) :=
  Equiv.ofBijective (fun x => (v.val*(x.1+x.2), v.val*(x.1-x.2))) (by
    apply Finite.injective_iff_bijective.mp
    intro x y h
    have h₁ := v.isUnit.mul_left_cancel (congrArg Prod.fst h : v.val*(x.1+x.2) = v.val*(y.1+y.2))
    have h₂ := v.isUnit.mul_left_cancel (congrArg Prod.snd h : v.val*(x.1-x.2) = v.val*(y.1-y.2))
    have hu : IsUnit (2 : ZMod m) := by
      simpa using (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_left.mpr ho)
    apply Prod.ext
    · apply hu.mul_left_cancel
      simpa only [add_add_sub_cancel, ← two_mul] using congrArg₂ (· + ·) h₁ h₂
    · apply hu.mul_left_cancel
      simpa only [add_sub_sub_cancel, ← two_mul] using congrArg₂ (· - ·) h₁ h₂)

private theorem parseval' (f : ZMod m → ℂ) :
    ∑ y, ‖transform f y‖ ^ 2 = (m:ℝ) * ∑ x, ‖f x‖ ^ 2 := by
  simpa only [EuclideanSpace.norm_sq_eq, WithLp.ofLp_toLp] using
    Flags.parseval (WithLp.toLp 2 f)

private theorem sq_product (f g : ZMod m → ℂ) :
    ∑ i : ZMod m × ZMod m, ‖f i.1 * g i.2‖ ^ 2 =
      (∑ x, ‖f x‖^2) * (∑ y, ‖g y‖^2) := by
  simp only [Fintype.sum_prod_type, norm_mul, mul_pow, ← mul_sum, ← sum_mul]

/-- The unnormalized four-linear Fourier sum. -/
def plain (v : (ZMod m)ˣ) (f g h j : ZMod m → ℂ) : ℂ :=
  ∑ x, ∑ y, ∑ z, ∑ w, f x * g y * h z * j w *
    character (v.val*((x+y)*z+(x-y)*w))

theorem plain_le (ho : Odd m) (v : (ZMod m)ˣ) (f g h j : ZMod m → ℂ) :
    ‖plain v f g h j‖ ≤ (m:ℝ)^3 * (rms f * rms g * rms h * rms j) := by
  let F (x : ZMod m × ZMod m) := f x.1 * g x.2
  let G (x : ZMod m × ZMod m) := transform h (shear ho v x).1 * transform j (shear ho v x).2
  have hplain : plain v f g h j = ∑ x, F x * G x := by
    rw [plain, Fintype.sum_prod_type]
    apply sum_congr rfl; intro x _
    apply sum_congr rfl; intro y _
    change _ = f x * g y * (transform h (v.val*(x+y)) * transform j (v.val*(x-y)))
    simp only [transform, sum_mul, mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl; intro z _
    apply sum_congr rfl; intro w _
    rw [mul_add, ← mul_assoc v.val, ← mul_assoc v.val, AddChar.map_add_eq_mul]
    ring
  have hG : ∑ x, ‖G x‖^2 = ((m:ℝ) * ∑ z, ‖h z‖^2) * (m * ∑ w, ‖j w‖^2) := by
    rw [← parseval' h, ← parseval' j, ← sq_product]
    exact Equiv.sum_comp (shear ho v) (fun i => ‖transform h i.1 * transform j i.2‖^2)
  rw [hplain]
  apply le_trans (norm_sum_le _ _)
  simp only [norm_mul]
  apply (sq_le_sq₀ (by positivity)
    (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg
      (rms_nonneg _) (rms_nonneg _)) (rms_nonneg _)) (rms_nonneg _)))).mp
  refine le_trans (sum_mul_sq_le_sq_mul_sq univ (fun x => ‖F x‖) (fun x => ‖G x‖)) (le_of_eq ?_)
  rw [hG, show ∑ x, ‖F x‖^2 = _ from sq_product f g]
  simp only [mul_pow, rms_sq]
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  field_simp

end A36.Mirror
