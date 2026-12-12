module

public import LeanPlayground.E17.PureBound

/-!
# Bounding one weight in an orthogonal expansion

Left orthogonality makes the squared Hilbert–Schmidt norm additive.
Right orthogonality allows a single term to be selected by contraction.
Neither family needs to be normalised and zero terms are permitted.
-/

@[expose] public noncomputable section
namespace E17
open Matrix
open scoped ComplexOrder

variable {H I : Type} [Fintype H] [Fintype I]

private theorem len_complex (w : H → ℂ) : star w ⬝ᵥ w = (sqLen w : ℂ) :=
  Complex.ext rfl (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg w)).2.symm

private theorem len_real (w : H → ℂ) : ∑ i, ‖w i‖^2 = sqLen w := by
  simp [sqLen, dotProduct, Complex.re_sum, Complex.conj_mul', ← Complex.ofReal_pow]

theorem orthogonal_hs2 (u v : I → H → ℂ)
    (hu : ∀ i j, i ≠ j → star (u i) ⬝ᵥ u j = 0) :
    hs2 (∑ t, vecMulVec (u t) (v t)) = ∑ t, sqLen (u t) * sqLen (v t) := by
  simp only [hs2, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum,
    Complex.re_sum, Matrix.conjTranspose_vecMulVec, Matrix.vecMulVec_mul_vecMulVec,
    Matrix.trace_vecMulVec, dotProduct_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single i]
  · rw [len_complex, len_complex, ← Complex.ofReal_mul, Complex.ofReal_re]
  · intro j hj
    simp [hu j i hj]

private theorem isolate (u v : I → H → ℂ)
    (hv : ∀ i j, i ≠ j → star (v i) ⬝ᵥ v j = 0) (i : I) :
    (∑ t, vecMulVec (u t) (v t)) *ᵥ star (v i) = (sqLen (v i) : ℂ) • u i := by
  rw [Matrix.sum_mulVec, Fintype.sum_eq_single i]
  · rw [Matrix.vecMulVec_mulVec, dotProduct_comm, len_complex]
    funext j
    exact mul_comm _ _
  · intro j hj
    rw [Matrix.vecMulVec_mulVec, dotProduct_comm, hv i j hj.symm]
    simp

theorem orthogonal_bound (u v : I → H → ℂ)
    (hu : ∀ i j, i ≠ j → star (u i) ⬝ᵥ u j = 0)
    (hv : ∀ i j, i ≠ j → star (v i) ⬝ᵥ v j = 0)
    (h : ∀ w : H → ℂ,
      2 * (∑ i, ‖((∑ t, vecMulVec (u t) (v t)) *ᵥ w) i‖^2) ≤
        hs2 (∑ t, vecMulVec (u t) (v t)) * (∑ i, ‖w i‖^2))
    (i : I) : 2 * (sqLen (u i) * sqLen (v i)) ≤ ∑ j, sqLen (u j) * sqLen (v j) := by
  rw [← orthogonal_hs2 u v hu]
  by_cases hz : sqLen (v i) = 0
  · rw [hz, mul_zero, mul_zero]
    exact hs2_nonneg _
  have hp := lt_of_le_of_ne (show 0 ≤ sqLen (v i) from
    (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg _)).1) (Ne.symm hz)
  have hh := h (star (v i))
  rw [isolate _ _ hv i] at hh
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    mul_pow, ← Finset.mul_sum, Pi.star_apply, norm_star, len_real] at hh
  apply le_of_mul_le_mul_right _ hp
  convert hh using 1
  ring

end E17
