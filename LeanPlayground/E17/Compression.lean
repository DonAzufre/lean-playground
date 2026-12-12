module

public import LeanPlayground.E17.Forms

/-!
# Cauchy–Schwarz bounds on a compressed matrix

The first application of Cauchy–Schwarz pairs the complex conjugate of
Bob's matrix with the compressed input. The second pairs two Gram matrices.
The resulting fourth powers avoid any choice of singular vectors.
-/

@[expose] public noncomputable section
namespace E17

open Matrix
open scoped ComplexOrder

variable {H J K : Type} [Fintype H] [Fintype J] [Fintype K]

theorem hs2_nonneg (A : Matrix J H ℂ) : 0 ≤ hs2 A :=
  (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg).1

theorem fourth_conjTranspose (A : Matrix J H ℂ) : fourth Aᴴ = fourth A := by
  simp only [fourth, hs2, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm Aᴴ]
  simp only [Matrix.mul_assoc]

private def coord (A : Matrix J H ℂ) (x : H × J × Bool) : ℝ :=
  if x.2.2 then (A x.2.1 x.1).re else (A x.2.1 x.1).im

private theorem trace_coords (A B : Matrix J H ℂ) :
    (Aᴴ * B).trace.re = ∑ x, coord A x * coord B x := by
  simp [Matrix.trace, Matrix.mul_apply, Complex.re_sum, Complex.mul_re,
    Fintype.sum_prod_type, coord]

theorem hs2_cs (A B : Matrix J H ℂ) : (Aᴴ * B).trace.re ^ 2 ≤ hs2 A * hs2 B := by
  simp only [hs2, trace_coords]
  simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (coord A) (coord B)

theorem hs2_mul_sq (A : Matrix J H ℂ) (B : Matrix H K ℂ) :
    hs2 (A * B) ^ 2 ≤ fourth A * fourth B := by
  have h := hs2_cs (Aᴴ * A) (B * Bᴴ)
  have e : hs2 (A * B) = ((Aᴴ * A)ᴴ * (B * Bᴴ)).trace.re := by
    simp only [hs2, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm Bᴴ]
    simp only [Matrix.mul_assoc]
  rw [e, ← fourth_conjTranspose A]
  simpa only [fourth, Matrix.conjTranspose_conjTranspose] using h

private theorem hs2_star (A : Matrix J H ℂ) :
    hs2 (A.map (star : ℂ → ℂ)) = hs2 A := by
  simp only [hs2, ← Matrix.transpose_conjTranspose, Matrix.conjTranspose_conjTranspose]
  rw [Matrix.transpose_conjTranspose, ← Matrix.conjTranspose_transpose, ← Matrix.transpose_mul,
    Matrix.trace_transpose]

theorem cut_cs (A B : Matrix J H ℂ) (Q : Matrix J J ℂ) (M : Matrix H H ℂ) :
    ((cut A Q B)ᴴ * M).trace.re ^ 4 ≤ hs2 B ^ 2 * fourth (Qᴴ * A) * fourth M := by
  have h := hs2_cs (B.map (star : ℂ → ℂ)) (Qᴴ * A * M)
  rw [hs2_star] at h
  have e : (cut A Q B)ᴴ * M = (B.map (star : ℂ → ℂ))ᴴ * (Qᴴ * A * M) := by
    simp only [cut, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [e, show 4 = 2 * 2 from rfl, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h 2).trans ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hs2_mul_sq (Qᴴ * A) M) (sq_nonneg _)

end E17
