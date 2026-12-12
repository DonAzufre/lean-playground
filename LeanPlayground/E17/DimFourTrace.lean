module

public import LeanPlayground.E17.DimFourBasic

/-!
# Third reduced moment in the edge basis

The site and edge index types may differ. The unstarred slots occur
in reverse order so the local kernel matches the integer certificate.
-/

@[expose] public noncomputable section
namespace E17.DimFour

open Matrix

variable {H J : Type} [Fintype H] [Fintype J]

private theorem trace_sums (U V : J → Matrix H H ℂ) :
    (∑ i, ∑ j, ∑ k, ∑ a, ∑ b, ∑ c,
      (U i * V c * U j * V b * U k * V a).trace) =
    ((∑ i, U i) * (∑ c, V c) * (∑ j, U j) * (∑ b, V b) *
      (∑ k, U k) * (∑ a, V a)).trace := by
  simp only [← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum]

omit [Fintype J] in
private theorem kernel_weight (D : J → Matrix H H ℂ) (v : J → ℂ) (a b : Tri J) :
    star (triVec v a) * (kernel D a b * triVec v b) =
      ((v a.1 • D a.1)ᴴ * (v b.2.2 • D b.2.2) * (v a.2.1 • D a.2.1)ᴴ *
        (v b.2.1 • D b.2.1) * (v a.2.2 • D a.2.2)ᴴ * (v b.1 • D b.1)).trace := by
  simp only [kernel, Matrix.of_apply, triVec, star_mul, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem kernel_trace (D : J → Matrix H H ℂ) (v : J → ℂ) :
    sixth (encode D v) = (star (triVec v) ⬝ᵥ (kernel D *ᵥ triVec v)).re := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, kernel_weight,
    Fintype.sum_prod_type]
  rw [trace_sums (fun i => (v i • D i)ᴴ) (fun j => v j • D j)]
  simp only [← Matrix.conjTranspose_sum, encode, sixth]
  rw [Matrix.trace_mul_comm _ (∑ i, v i • D i)]
  simp only [Matrix.mul_assoc]

end E17.DimFour
