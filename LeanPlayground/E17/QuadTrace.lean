module

public import LeanPlayground.E17.Quad

/-!
# The fourth reduced moment as a quadratic form

The unstarred factors enter the trace in the order 1, 4, 3, 2. Expanding
the four copies of the code vector gives the same sum in any slot order.
-/

@[expose] public noncomputable section
namespace E17
open Matrix

variable {H : Type} [Fintype H]

private theorem quad_sums (U V : H → Matrix H H ℂ) :
    (∑ i, ∑ j, ∑ k, ∑ l, ∑ a, ∑ b, ∑ c, ∑ d,
      (U i * V a * U j * V d * U k * V c * U l * V b).trace) =
    ((∑ i, U i) * (∑ a, V a) * (∑ j, U j) * (∑ d, V d) *
      (∑ k, U k) * (∑ c, V c) * (∑ l, U l) * (∑ b, V b)).trace := by
  simp only [← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum]

private theorem quad_weight (D : H → Matrix H H ℂ) (v : H → ℂ) (a b : Four H) :
    star (quadVec v a) * (quadK D a b * quadVec v b) =
      ((v a.1 • D a.1)ᴴ * (v b.1 • D b.1) * (v a.2.1 • D a.2.1)ᴴ *
        (v b.2.2.2 • D b.2.2.2) * (v a.2.2.1 • D a.2.2.1)ᴴ *
        (v b.2.2.1 • D b.2.2.1) * (v a.2.2.2 • D a.2.2.2)ᴴ * (v b.2.1 • D b.2.1)).trace := by
  simp only [quadK, Matrix.of_apply, quadVec, star_mul, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem quad_trace (D : H → Matrix H H ℂ) (v : H → ℂ) :
    eighth (code D v) = (star (quadVec v) ⬝ᵥ ((quadK D) *ᵥ (quadVec v))).re := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, quad_weight,
    Fintype.sum_prod_type]
  rw [quad_sums (fun i => (v i • D i)ᴴ) (fun j => v j • D j)]
  simp only [← Matrix.conjTranspose_sum, code, eighth, hs2, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  rw [Matrix.trace_mul_comm _ (∑ i, v i • D i)]
  simp only [Matrix.mul_assoc]

end E17
