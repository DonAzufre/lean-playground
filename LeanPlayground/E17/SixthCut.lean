module

public import LeanPlayground.E17.Cube
public import LeanPlayground.E17.Compression
public import LeanPlayground.E17.Resolvent

/-!
# A sixth-moment bound after compression

Apply Cauchy–Schwarz twice, first to `E` and `E Y`, then to `X M` and
`Y M`, with `X = Eᴴ E` and `Y = M Mᴴ`. A bound on the output Gram matrix
of `E` controls the squared norm of `X M`. Taking `E = Q A` for the same
resolvent cutoff as in the fourth-moment estimate makes this uniform in
the other two matrices.
-/

@[expose] public noncomputable section
namespace E17

open Matrix
open scoped ComplexOrder

variable {H J : Type} [Fintype H] [Fintype J]

private theorem cubic_estimate {m a u v w z : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a)
    (hu : 0 ≤ u) (hz : 0 ≤ z) (h₁ : u ^ 2 ≤ a * v) (h₂ : v ^ 2 ≤ w * z)
    (h₃ : m * w ≤ 16 * a * u) : m * u ^ 3 ≤ 16 * a ^ 3 * z := by
  rcases hu.eq_or_lt with h | h
  · rw [← h, zero_pow (by decide : 3 ≠ 0), mul_zero]
    positivity
  apply le_of_mul_le_mul_left _ h
  calc
    u * (m * u ^ 3) = m * (u ^ 2) ^ 2 := by ring
    _ ≤ m * (a * v) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h₁ 2) hm
    _ = (m * a ^ 2) * v ^ 2 := by rw [mul_pow, mul_assoc]
    _ ≤ (m * a ^ 2) * (w * z) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = (m * w) * (a ^ 2 * z) := by ring
    _ ≤ (16 * a * u) * (a ^ 2 * z) := mul_le_mul_of_nonneg_right h₃ (by positivity)
    _ = u * (16 * a ^ 3 * z) := by ring

/-- Testing the Gram bound on the columns of `E M` controls the middle
factor in the second Cauchy–Schwarz estimate. -/
private theorem test_gram [DecidableEq J] (E : Matrix J H ℂ) (M : Matrix H H ℂ)
    {m a : ℝ} (h : ((16 * a) • (1 : Matrix J J ℂ) - m • (E * Eᴴ)).PosSemidef) :
    m * hs2 (Eᴴ * E * M) ≤ 16 * a * hs2 (E * M) := by
  have hp := (Complex.nonneg_iff.mp (h.conjTranspose_mul_mul_same (E * M)).trace_nonneg).1
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul] at hp
  apply sub_nonneg.mp
  simpa only [hs2, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    using hp

private theorem compressed_cube [DecidableEq J] (E : Matrix J H ℂ) (M : Matrix H H ℂ)
    {m a : ℝ} (hm : 0 ≤ m) (ha : hs2 E ≤ a)
    (h : ((16 * a) • (1 : Matrix J J ℂ) - m • (E * Eᴴ)).PosSemidef) :
    m * hs2 (E * M) ^ 3 ≤ 16 * a ^ 3 * sixth M := by
  let X := Eᴴ * E
  let Y := M * Mᴴ
  have hx : Xᴴ = X := (Matrix.posSemidef_conjTranspose_mul_self E).isHermitian.eq
  have hy : Yᴴ = Y := (Matrix.posSemidef_self_mul_conjTranspose M).isHermitian.eq
  have e₁ : (Eᴴ * (E * Y)).trace.re = hs2 (E * M) := by
    rw [hs2, Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm Mᴴ]
    simp only [Y, Matrix.mul_assoc]
  have e₂ : ((X * M)ᴴ * (Y * M)).trace.re = hs2 (E * Y) := by
    rw [Matrix.conjTranspose_mul, hx, ← Matrix.mul_assoc _ Y, Matrix.trace_mul_cycle,
      hs2, Matrix.conjTranspose_mul, hy]
    simp only [X, Y, Matrix.mul_assoc]
  have e₃ : hs2 (Y * M) = sixth M := by
    rw [hs2, Matrix.conjTranspose_mul, hy, Matrix.mul_assoc, Matrix.trace_mul_comm Mᴴ]
    simp only [sixth, Y, Matrix.mul_assoc]
  have h₁ := hs2_cs E (E * Y)
  have h₂ := hs2_cs (X * M) (Y * M)
  rw [e₁] at h₁
  rw [e₂] at h₂
  rw [← e₃]
  exact cubic_estimate hm ((hs2_nonneg E).trans ha) (hs2_nonneg _) (hs2_nonneg _)
    (h₁.trans (mul_le_mul_of_nonneg_right ha (hs2_nonneg _))) h₂ (test_gram E M h)

/-- The squared pairing is controlled by the squared Hilbert–Schmidt norms
of the second input and the compressed test matrix. -/
theorem cut_sq (A B : Matrix J H ℂ) (Q : Matrix J J ℂ) (M : Matrix H H ℂ)
    (hQ : Q.IsHermitian) :
    ((cut A Q B)ᴴ * M).trace.re ^ 2 ≤ hs2 B * hs2 (Q * A * M) := by
  have h := hs2_cs (B.map (star : ℂ → ℂ)) (Q * A * M)
  have hb : hs2 (B.map (star : ℂ → ℂ)) = hs2 B := by
    simp only [hs2, ← Matrix.transpose_conjTranspose, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.transpose_conjTranspose, ← Matrix.conjTranspose_transpose, ← Matrix.transpose_mul,
      Matrix.trace_transpose]
  rw [hb] at h
  simpa only [cut, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hQ.eq,
    Matrix.mul_assoc] using h

/-- A single cutoff controls the sixth power of the pairing with every
test matrix, simultaneously for all choices of Bob's matrix. -/
theorem sixth_cut_at [DecidableEq J] (A : Matrix J H ℂ) {m : ℝ} (hm : 0 < m) :
    ∃ Q : Matrix J J ℂ, hs2 (1 - Q) ≤ m / 16 ∧
      ∀ (B : Matrix J H ℂ) (M : Matrix H H ℂ),
        m * ((cut A Q B)ᴴ * M).trace.re ^ 6 ≤
          16 * (hs2 A * hs2 B) ^ 3 * sixth M := by
  obtain ⟨Q, hQ, hcost, hnorm, hgram⟩ := gram_cutoff_at A hm
  refine ⟨Q, hcost, fun B M => ?_⟩
  have h := compressed_cube (Q * A) M hm.le hnorm hgram
  have hcs := pow_le_pow_left₀ (sq_nonneg _) (cut_sq A B Q M hQ) 3
  rw [show 6 = 2 * 3 from rfl, pow_mul]
  apply (mul_le_mul_of_nonneg_left hcs hm.le).trans
  calc
    _ = hs2 B ^ 3 * (m * hs2 (Q * A * M) ^ 3) := by ring
    _ ≤ hs2 B ^ 3 * (16 * hs2 A ^ 3 * sixth M) :=
      mul_le_mul_of_nonneg_left h (pow_nonneg (hs2_nonneg B) _)
    _ = _ := by ring

theorem sixth_cut [DecidableEq J] [Nonempty J] (A : Matrix J H ℂ) :
    ∃ Q : Matrix J J ℂ, hs2 (1 - Q) ≤ (Fintype.card J : ℝ) / 16 ∧
      ∀ (B : Matrix J H ℂ) (M : Matrix H H ℂ),
        (Fintype.card J : ℝ) * ((cut A Q B)ᴴ * M).trace.re ^ 6 ≤
          16 * (hs2 A * hs2 B) ^ 3 * sixth M :=
  sixth_cut_at A (Nat.cast_pos.mpr Fintype.card_pos)

end E17
