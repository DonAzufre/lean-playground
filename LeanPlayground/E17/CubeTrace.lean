module

public import LeanPlayground.E17.Cube

/-!
# The third reduced moment as a quadratic form

A cyclic shift of the three unstarred slots turns the six matrix factors
in the trace into the entries of the three-replica operator.
-/

@[expose] public noncomputable section
namespace E17
open Matrix

variable {H : Type} [Fintype H]

private theorem trace_sums (U V : H → Matrix H H ℂ) :
    (∑ i, ∑ j, ∑ k, ∑ a, ∑ b, ∑ c,
      (U i * V c * U j * V a * U k * V b).trace) =
    ((∑ i, U i) * (∑ c, V c) * (∑ j, U j) * (∑ a, V a) *
      (∑ k, U k) * (∑ b, V b)).trace := by
  simp only [← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum]

private theorem cube_weight (D : H → Matrix H H ℂ) (v : H → ℂ) (a b : Tri H) :
    star (triVec v a) * (cubeK D a b * triVec v b) =
      ((v a.1 • D a.1)ᴴ * (v b.2.2 • D b.2.2) * (v a.2.1 • D a.2.1)ᴴ *
        (v b.1 • D b.1) * (v a.2.2 • D a.2.2)ᴴ * (v b.2.1 • D b.2.1)).trace := by
  simp only [cubeK, Matrix.of_apply, triVec, star_mul, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem cube_trace (D : H → Matrix H H ℂ) (v : H → ℂ) :
    sixth (code D v) = (star (triVec v) ⬝ᵥ ((cubeK D) *ᵥ (triVec v))).re := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, cube_weight,
    Fintype.sum_prod_type]
  rw [trace_sums (fun i => (v i • D i)ᴴ) (fun j => v j • D j)]
  simp only [← Matrix.conjTranspose_sum, code, sixth]
  rw [Matrix.trace_mul_comm _ (∑ i, v i • D i)]
  simp only [Matrix.mul_assoc]

end E17
