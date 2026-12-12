module

public import LeanPlayground.A36.Flags.Trace
public import LeanPlayground.A36.Ramanujan.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projection onto a space with primitive Fourier support

The real part of the Hermitian projection gives the quadratic form on
real vectors. Testing the projection on a set indicator and on its
primitive Fourier projection gives two forms of Bessel's inequality.
-/

@[expose] public noncomputable section

namespace A36.Cubic

open Finset ThreePrime Ramanujan
open scoped InnerProductSpace ComplexConjugate

variable {n r : ℕ} [NeZero n] (a : Fin r → EuclideanSpace ℂ (ZMod n))

/-- Real part of the matrix of the Hermitian projection when `a` is
an orthonormal family. -/
def projection (i j : ZMod n) : ℝ := (∑ l, a l i * conj (a l j)).re

omit [NeZero n] in
theorem projection_symm (i j : ZMod n) : projection a i j = projection a j i := by
  unfold projection
  rw [← Complex.conj_re (∑ l, a l j * conj (a l i))]
  simp only [map_sum, map_mul, starRingEnd_self_apply, mul_comm]

omit [NeZero n] in
theorem projection_diag (i : ZMod n) : projection a i i = ∑ l, ‖a l i‖^2 := by
  simp only [projection, Complex.re_sum, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

omit [NeZero n] in
theorem projection_dist (i j : ZMod n) :
    projection a i i + projection a j j - 2 * projection a i j = ∑ l, ‖a l i - a l j‖^2 := by
  rw [projection_diag, projection_diag, projection_symm a i j, projection, Complex.re_sum,
    mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [@norm_sub_sq ℂ, RCLike.inner_apply, RCLike.re_to_complex]
  ring

theorem projection_zero (hn : 1 < n)
    (hu : ∀ l k, ¬ IsUnit k → transform (a l) k = 0) (i : ZMod n) :
    ∑ j, projection a i j = 0 := by
  let : Fact (1 < n) := ⟨hn⟩
  have hz (l) : ∑ j, a l j = 0 := by simpa [transform] using hu l 0 not_isUnit_zero
  unfold projection
  rw [← Complex.re_sum, sum_comm]
  simp only [← mul_sum, ← map_sum, hz, map_zero, mul_zero, sum_const_zero, Complex.zero_re]

theorem projection_trace (ha : Orthonormal ℂ a) : ∑ i, projection a i i = (r : ℝ) := by
  simp_rw [projection_diag]
  rw [sum_comm]
  simp only [← EuclideanSpace.norm_sq_eq, ha.norm_eq_one, one_pow, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

omit [NeZero n] in
theorem projection_square (B : Finset (ZMod n)) :
    ∑ i ∈ B, ∑ j ∈ B, projection a i j = ∑ l, ‖∑ i ∈ B, a l i‖^2 := by
  unfold projection
  simp_rw [← Complex.re_sum]
  rw [sum_comm (s := B) (t := B)]
  simp_rw [sum_comm (s := B) (t := univ)]
  rw [Complex.re_sum]
  refine sum_congr rfl fun l _ => ?_
  simp only [← sum_mul, ← mul_sum, ← map_sum, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem projection_cap (ha : Orthonormal ℂ a) (B : Finset (ZMod n)) :
    ∑ i ∈ B, ∑ j ∈ B, projection a i j ≤ (B.card : ℝ) := by
  let v : EuclideanSpace ℂ (ZMod n) := WithLp.toLp 2 fun i => if i ∈ B then 1 else 0
  have hv : ‖v‖^2 = (B.card : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [v, apply_ite]
  rw [projection_square, ← hv]
  refine le_trans (le_of_eq ?_) (ha.sum_inner_products_le (s := univ) v)
  refine sum_congr rfl fun l _ => ?_
  rw [norm_inner_symm, PiLp.inner_apply]
  simp [v, RCLike.inner_apply, mul_ite]

private def test (B : Finset (ZMod n)) : EuclideanSpace ℂ (ZMod n) :=
  WithLp.toLp 2 fun i => ∑ b ∈ B, ∑ k : (ZMod n)ˣ, character (k.val * (i-b))

private theorem test_real (B : Finset (ZMod n)) (i : ZMod n) :
    test B i = ((n.totient * ∑ b ∈ B, ρ (i-b) : ℝ) : ℂ) := by
  simp only [test, WithLp.ofLp_toLp, sum_character_units, ← mul_sum, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_sum]

private theorem test_support (B : Finset (ZMod n)) (l : ZMod n) (hl : ¬IsUnit l) :
    transform (test B) l = 0 := by
  simp only [transform, test, WithLp.ofLp_toLp, sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun b _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun k _ => ?_
  have hn : k.val + l ≠ 0 := fun h => hl ((eq_neg_of_add_eq_zero_right h).symm ▸ k.isUnit.neg)
  have he (i : ZMod n) : k.val * (i-b) + l*i = -(k.val*b) + i*(k.val+l) := by ring
  simp_rw [← AddChar.map_add_eq_mul, he]
  simp only [AddChar.map_add_eq_mul, ← mul_sum, sum_character, ite_eq_right hn, mul_zero]

private theorem reproduce (B : Finset (ZMod n)) (v : EuclideanSpace ℂ (ZMod n))
    (hu : ∀ k, ¬IsUnit k → transform v k = 0) :
    ⟪test B, v⟫_ℂ = (n : ℂ) * ∑ i ∈ B, v i := by
  have hc (i) : conj (test B i) = test B i := by rw [test_real, Complex.conj_ofReal]
  simp only [PiLp.inner_apply, RCLike.inner_apply, hc]
  simp only [test, WithLp.ofLp_toLp, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  have he (k i : ZMod n) : k*(i-b) = k*i + -(k*b) := by ring
  calc
    _ = ∑ k : (ZMod n)ˣ, transform v k.val * character (-(k.val*b)) := by
      simp only [transform, sum_mul, he, AddChar.map_add_eq_mul, mul_assoc]
    _ = ∑ k, transform v k * character (-(k*b)) := by
      refine Fintype.sum_of_injective Units.val Units.val_injective _ _ ?_ (fun _ => rfl)
      intro k hk
      have h : ¬IsUnit k := fun hu => hk ⟨hu.unit, hu.unit_spec⟩
      rw [hu k h, zero_mul]
    _ = (n : ℂ) * v b := by
      simp only [transform, sum_mul, mul_assoc, ← AddChar.map_add_eq_mul, ← he]
      rw [sum_comm]
      simp [← mul_sum, sum_character, sub_eq_zero, mul_comm]

private theorem test_norm (B : Finset (ZMod n)) :
    ‖test B‖^2 = (n : ℝ) * (n.totient * ∑ i ∈ B, ∑ j ∈ B, ρ (i-j)) := by
  have h := reproduce B (test B) (test_support B)
  rw [inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  simpa only [test_real, ← mul_sum, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_sum, RCLike.ofReal_eq_complex_ofReal] using h

/-- Bessel on the primitive Fourier projection of a set indicator. -/
theorem projection_primitive (ha : Orthonormal ℂ a)
    (hu : ∀ l k, ¬ IsUnit k → transform (a l) k = 0) (B : Finset (ZMod n)) :
    (n : ℝ) * (∑ i ∈ B, ∑ j ∈ B, projection a i j) ≤
      n.totient * ∑ i ∈ B, ∑ j ∈ B, ρ (i-j) := by
  rw [projection_square]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos n) : (0 : ℝ) < n)
  rw [← test_norm, ← mul_assoc, ← sq, mul_sum]
  refine le_trans (le_of_eq ?_) (ha.sum_inner_products_le (s := univ) (test B))
  refine sum_congr rfl fun l _ => ?_
  rw [norm_inner_symm, reproduce B _ (hu l), norm_mul, mul_pow, Complex.norm_natCast]

end A36.Cubic
