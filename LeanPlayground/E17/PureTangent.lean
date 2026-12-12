module

public import LeanPlayground.E17.WedgeGram

/-!
# First variation at a saturated Gram inequality

For a saturating vector, the slack of the inequality has no constant
term. Nonnegativity along both real and imaginary perturbations forces
the two mixed terms to vanish separately.
-/

@[expose] public noncomputable section
namespace E17
open Matrix
open scoped ComplexOrder

private theorem linear_vanish {a b : ℂ}
    (h : ∀ t : ℝ, 0 ≤ (t : ℂ) * b + ((t^2 : ℝ) : ℂ) * a) : b = 0 := by
  have ht (t : ℝ) : 0 ≤ t * b.re + t^2 * a.re ∧ 0 = t * b.im + t^2 * a.im := by
    simpa only [Complex.nonneg_iff, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero] using h t
  apply Complex.ext
  · have ha : 0 < a.re + 1 := by linarith only [(ht 1).1, (ht (-1)).1]
    have hf := (ht (-(b.re / (a.re + 1)))).1
    field_simp at hf
    rw [Complex.zero_re]
    nlinarith only [hf]
  · rw [Complex.zero_im]
    linarith only [(ht 1).2, (ht (-1)).2]

private theorem mixed_vanish {p q r : ℂ}
    (h : ∀ t : ℂ, 0 ≤ t * p + star t * q + t * star t * r) : p = 0 := by
  have hu (u : ℂ) : u * p + star u * q = 0 := by
    apply linear_vanish (a := u * star u * r)
    intro t
    apply (h ((t : ℂ) * u)).trans_eq
    simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.ofReal_pow]
    ring
  have hr := hu 1
  have hi := hu Complex.I
  rw [star_one, one_mul, one_mul] at hr
  rw [Complex.star_def, Complex.conj_I] at hi
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination Complex.I / 2 * hr + hi / 2

variable {H J : Type} [Fintype H] [Fintype J]

private def slack (y : H → ℂ) (X : Matrix H H ℂ) : ℂ :=
  X.trace * (star y ⬝ᵥ y) - 2 * (star y ⬝ᵥ X *ᵥ y)

private theorem slack_eq (y : H → ℂ) (M : Matrix H J ℂ) :
    slack y (M * Mᴴ) = ((hs2 M * sqLen y - 2 * sqLen (Mᴴ *ᵥ y) : ℝ) : ℂ) := by
  have ht : (hs2 M : ℂ) = (M * Mᴴ).trace := by
    rw [hs2, Matrix.trace_mul_comm]
    exact Complex.ext rfl
      (Complex.nonneg_iff.mp (Matrix.posSemidef_self_mul_conjTranspose M).trace_nonneg).2
  rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
    ht, Wedge.complex_length, ← Wedge.gram_length, Matrix.conjTranspose_conjTranspose]
  rfl

private theorem slack_expand (y : H → ℂ) (M N : Matrix H J ℂ) (t : ℂ) :
    slack y ((M + t • N) * (M + t • N)ᴴ) =
      slack y (M * Mᴴ) + (t * slack y (N * Mᴴ) + star t * slack y (M * Nᴴ) +
        t * star t * slack y (N * Nᴴ)) := by
  simp only [slack, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  ring

/-- A vector saturating the left Gram inequality at `M` annihilates its
first variation in every admissible complex direction `N`. -/
theorem pure_tangent {M N : Matrix H J ℂ}
    (h : ∀ (t : ℂ) (z : H → ℂ),
      2 * sqLen ((M + t • N)ᴴ *ᵥ z) ≤ hs2 (M + t • N) * sqLen z)
    (y : H → ℂ) (hy : 2 * sqLen (Mᴴ *ᵥ y) = hs2 M * sqLen y) :
    2 * (star y ⬝ᵥ (N * Mᴴ) *ᵥ y) = (N * Mᴴ).trace * (star y ⬝ᵥ y) := by
  have hz : slack y (M * Mᴴ) = 0 := by rw [slack_eq, hy, sub_self, Complex.ofReal_zero]
  have ht (t : ℂ) : 0 ≤ slack y ((M + t • N) * (M + t • N)ᴴ) := by
    rw [slack_eq]
    exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (h t y), rfl⟩
  simp only [slack_expand, hz, zero_add] at ht
  exact (sub_eq_zero.mp (show slack y (N * Mᴴ) = 0 from mixed_vanish ht)).symm

end E17
