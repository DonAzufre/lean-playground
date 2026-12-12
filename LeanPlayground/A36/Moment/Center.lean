module

public import LeanPlayground.A36.Moment.Square
import Mathlib.Tactic.Ring

/-!
# Centering all four factors in the reflected trace

The Fourier transform of a sign vector is twice the support kernel
minus a point mass. In the product of the two kernels the point masses
meet at the unique fixed point of reflection. The two mixed terms
cancel the spatial centering correction by Fourier orthogonality.
-/

@[expose] public noncomputable section

namespace A36.Moment

open Finset ThreePrime Flags

variable {n : ℕ} [NeZero n]

/-- Center an indicator and rescale it to absolute value one. -/
def sign (S : Finset (ZMod n)) (x : ZMod n) : ℝ := if x ∈ S then 1 else -1

omit [NeZero n] in
theorem norm_sign (S : Finset (ZMod n)) (x : ZMod n) : ‖(sign S x : ℂ)‖ ≤ 1 := by
  unfold sign
  split <;> simp

private theorem sign_sum (S : Finset (ZMod n)) (f : ZMod n → ℝ) :
    ∑ x, sign S x * f x = 2 * (∑ x ∈ S, f x) - ∑ x, f x := by
  have h (x : ZMod n) : sign S x * f x = 2 * (if x ∈ S then f x else 0) - f x := by
    unfold sign
    split <;> ring
  simp_rw [h, sum_sub_distrib, ← mul_sum]
  simp

private theorem convolution {T : Finset (ZMod n)} (hT : ∀ x, -x ∈ T ↔ x ∈ T) (x : ZMod n) :
    (∑ y, coeff T (x+y) * coeff T (x-y)) = n * coeff T (2*x) := by
  let v (k : ZMod n) := if k ∈ T then character (k*x) else 0
  have hv (y : ZMod n) : transform v y = (coeff T (x+y):ℂ) := by
    rw [cast_coeff hT]
    simp [transform, v, ite_mul, ← AddChar.map_add_eq_mul, mul_add, mul_comm y]
  have hv₂ : (∑ k, v k * v k) = (coeff T (2*x):ℂ) := by
    rw [cast_coeff hT]
    simp [v, ite_mul, ← AddChar.map_add_eq_mul, two_mul, mul_add]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, ← hv₂,
    ← transform_pairing]
  simp only [hv, Complex.ofReal_mul, sub_eq_add_neg]

private theorem spatial (S : Finset (ZMod n)) {T : Finset (ZMod n)}
    (hT : ∀ x, -x ∈ T ↔ x ∈ T) :
    (∑ x, ∑ y, sign S x * sign S y * (coeff T (x+y) * coeff T (x-y))) =
      4*reflected S T - 4*n*first S T + n * ∑ x, coeff T (2*x) := by
  let K (x y : ZMod n) := coeff T (x+y) * coeff T (x-y)
  have sym (x y : ZMod n) : K x y = K y x := by
    unfold K
    rw [add_comm, ← coeff_neg T (x-y), neg_sub]
  have sumK (x : ZMod n) : ∑ y, K x y = n * coeff T (2*x) := convolution hT x
  have rect : (∑ x, ∑ y ∈ S, K x y) = n*first S T := by
    rw [sum_comm, first, mul_sum]
    exact sum_congr rfl fun y _ => (sum_congr rfl fun x _ => sym x y).trans (sumK y)
  change (∑ x, ∑ y, sign S x * sign S y * K x y) =
    4*(∑ x ∈ S, ∑ y ∈ S, K x y) - 4*n*first S T + _
  simp_rw [mul_assoc, ← mul_sum, sign_sum, sumK, sum_sub_distrib, ← mul_sum]
  rw [rect, first]
  ring

private def centered (T : Finset (ZMod n)) (h : ZMod n) :=
  2 * coeff T h - if h=0 then (n:ℝ) else 0

private theorem row_center (ho : Odd n) {S : Finset (ZMod n)}
    (hS : ∀ x, -x ∈ S ↔ x ∈ S) (T : Finset (ZMod n)) (x : ZMod n) :
    (∑ y, sign S x * sign S y * (centered T (x+y) * centered T (x-y))) =
    4*(∑ y, sign S x * sign S y * (coeff T (x+y) * coeff T (x-y))) -
      4*n*coeff T (2*x) + (if x=0 then (n:ℝ)^2 else 0) := by
  have sq : sign S x * sign S x = 1 := by unfold sign; split <;> norm_num
  have neg : sign S (-x) = sign S x := by simp [sign, hS]
  have step (y : ZMod n) :
      sign S x * sign S y * (centered T (x+y) * centered T (x-y)) =
      4*(sign S x * sign S y * (coeff T (x+y) * coeff T (x-y))) -
        (if -x=y then 2*n*coeff T (2*x) else 0) -
        (if x=y then 2*n*coeff T (2*x) - (if x=0 then (n:ℝ)^2 else 0) else 0) := by
    simp only [centered, sub_eq_zero, ← neg_eq_iff_add_eq_zero]
    by_cases h : x = y
    · subst y
      simp only [ite_true, sq, sub_self, ← two_mul,
        show -x=x ↔ x=0 from (eq_comm.trans (double_zero ho x))]
      split
      · subst x; simp; ring
      · ring
    · by_cases h' : -x = y
      · subst y
        simp [h, sub_neg_eq_add, ← two_mul, neg, sq]
        ring
      · simp [h, h']
        ring
  simp_rw [step, sum_sub_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true]
  ring

private theorem centered_total (ho : Odd n) {S T : Finset (ZMod n)}
    (hS : ∀ x, -x ∈ S ↔ x ∈ S) (hT : ∀ x, -x ∈ T ↔ x ∈ T) :
    (∑ x, ∑ y, sign S x * sign S y * (centered T (x+y) * centered T (x-y))) =
    16 * reflected S T - 16*n*first S T + (n:ℝ)^2 := by
  simp_rw [row_center ho hS, sum_add_distrib, sum_sub_distrib, ← mul_sum, spatial S hT,
    sum_ite_eq', mem_univ, ite_true]
  ring

private theorem sign_transform {T : Finset (ZMod n)} (hT : ∀ x, -x ∈ T ↔ x ∈ T)
    (u : (ZMod n)ˣ) (h : ZMod n) :
    ∑ z, (sign T z : ℂ)*character (u.val*(h*z)) = (centered (twist u⁻¹ T) h : ℂ) := by
  have hs (z : ZMod n) :
      (sign T z : ℂ) * character (u.val*(h*z)) =
      2 * (if z ∈ T then character (u.val*(h*z)) else 0) - character (z*(u.val*h)) := by
    unfold sign
    rw [show z*(u.val*h) = u.val*(h*z) by ring]
    split <;> simp
    ring
  have hz : u.val*h = 0 ↔ h = 0 :=
    ⟨fun h' => u.isUnit.mul_left_cancel (h'.trans (mul_zero _).symm),
      fun h' => by rw [h', mul_zero]⟩
  simp_rw [hs, sum_sub_distrib, ← mul_sum, sum_character]
  by_cases he : h = 0 <;> simp [centered, coeff_twist hT, hz, he]

theorem center (ho : Odd n) {S T : Finset (ZMod n)}
    (hS : ∀ x, -x ∈ S ↔ x ∈ S) (hT : ∀ x, -x ∈ T ↔ x ∈ T)
    (u : (ZMod n)ˣ) :
    (∑ x, ∑ y, ∑ z, ∑ w, (sign S x:ℂ) * sign S y * sign T z * sign T w *
      character (u.val * ((x+y)*z + (x-y)*w))) =
    ((16 * reflected S (twist u⁻¹ T) - 16*n*first S (twist u⁻¹ T) + (n:ℝ)^2 : ℝ):ℂ) := by
  rw [← centered_total ho hS (symm_twist hT _), Complex.ofReal_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [Complex.ofReal_mul, ← sign_transform hT u, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  rw [mul_add, AddChar.map_add_eq_mul]
  ring

end A36.Moment
