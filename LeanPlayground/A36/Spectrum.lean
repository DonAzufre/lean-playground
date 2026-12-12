module

public import LeanPlayground.A36.Character
public import Mathlib.Algebra.Field.GeomSum

/-! # Spectrum of a cycle and exact multiplicative constraints on its phases -/

@[expose] public section

namespace A36

open scoped Real
open Finset

variable {n : ℕ}

noncomputable def eigenvalue (k : ZMod n) : ℝ :=
  2 * Real.cos (2 * π * (k.val : ℝ) / (n : ℝ))

noncomputable def phase (t : ℝ) (k : ZMod n) : ℂ :=
  Complex.exp (↑(t * eigenvalue k) * Complex.I)

@[simp] theorem phase_ne_zero (t : ℝ) (k : ZMod n) : phase t k ≠ 0 :=
  Complex.exp_ne_zero _

@[simp] theorem norm_phase (t : ℝ) (k : ZMod n) : ‖phase t k‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

variable [NeZero n]

theorem eigenvalue_eq (j : ZMod n) :
    (eigenvalue j : ℂ) = character j + character (-j) := by
  rw [AddChar.map_neg_eq_inv, character_apply, ← Complex.exp_neg, eigenvalue,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos, neg_mul]
  ring

@[simp] theorem phase_neg (t : ℝ) (j : ZMod n) : phase t (-j) = phase t j := by
  simp only [phase, Complex.ofReal_mul, eigenvalue_eq, neg_neg, add_comm (character (-j))]

private theorem char_geometric (a b : ZMod n) (p : ℕ) (hb : b ≠ 0)
    (hp : (p : ZMod n) * b = 0) :
    ∑ j ∈ range p, character (a + (j : ZMod n) * b) = 0 := by
  have hne : character b ≠ 1 := mt (character_eq_one_iff b).mp hb
  have he : character b ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, hp, AddChar.map_zero_eq_one]
  simp_rw [AddChar.map_add_eq_mul, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  rw [← mul_sum, geom_sum_eq hne, he, sub_self, zero_div, mul_zero]

/-- The product along a nontrivial cyclic progression is one when the step
returns to zero after `p` terms. The progression need not have prime length. -/
theorem phase_prod (t : ℝ) (a b : ZMod n) (p : ℕ) (hb : b ≠ 0)
    (hp : (p : ZMod n) * b = 0) :
    ∏ j ∈ range p, phase t (a + (j : ZMod n) * b) = 1 := by
  have hs : ∑ j ∈ range p, (eigenvalue (a + (j : ZMod n) * b) : ℂ) = 0 := by
    simp_rw [eigenvalue_eq, neg_add, ← mul_neg]
    rw [sum_add_distrib, char_geometric a b p hb hp,
      char_geometric (-a) (-b) p (neg_ne_zero.mpr hb) (by rw [mul_neg, hp, neg_zero]), zero_add]
  simp only [phase, Complex.ofReal_mul]
  rw [← Complex.exp_sum, ← sum_mul, ← mul_sum, hs, mul_zero, zero_mul, Complex.exp_zero]

end A36
