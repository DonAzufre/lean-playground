module

public import LeanPlayground.E17.Quad

/-!
# An eighth-moment bound after compression

For the output Gram matrix `Y = M Mᴴ`, Cauchy–Schwarz bounds the square
of `hs2 (E M)` by the product of `hs2 E` and `hs2 (E Y)`. Applying the
fourth-moment estimate to the latter factor gives the eighth moment of
`M`. Both factors involving `E = Q A` are controlled by the same cutoff.
-/

@[expose] public noncomputable section
namespace E17

open Matrix
open scoped ComplexOrder

variable {H J : Type} [Fintype H] [Fintype J]

theorem compressed_fourth (E : Matrix J H ℂ) (M : Matrix H H ℂ) :
    hs2 (E * M) ^ 4 ≤ hs2 E ^ 2 * (fourth E * eighth M) := by
  let Y := M * Mᴴ
  have hy : Yᴴ = Y := (Matrix.posSemidef_self_mul_conjTranspose M).isHermitian.eq
  have e : (Eᴴ * (E * Y)).trace.re = hs2 (E * M) := by
    rw [hs2, Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm Mᴴ]
    simp only [Y, Matrix.mul_assoc]
  have h₁ := hs2_cs E (E * Y)
  have h₂ := hs2_mul_sq E Y
  rw [e] at h₁
  rw [show fourth Y = eighth M by rw [fourth, hy]; rfl] at h₂
  rw [show 4 = 2 * 2 from rfl, pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) h₁ 2).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)

private theorem compressed_bound [DecidableEq J] (E : Matrix J H ℂ) (M : Matrix H H ℂ)
    {m a : ℝ} (hm : 0 ≤ m) (ha : hs2 E ≤ a)
    (h : ((16 * a) • (1 : Matrix J J ℂ) - m • (E * Eᴴ)).PosSemidef) :
    m * hs2 (E * M) ^ 4 ≤ 16 * a ^ 4 * eighth M := by
  have hE := hs2_nonneg E
  have ha₀ := hE.trans ha
  have hM : 0 ≤ eighth M := hs2_nonneg _
  have he := fourth_le_of_gram E _ _ h
  calc
    _ ≤ m * (hs2 E ^ 2 * (fourth E * eighth M)) :=
      mul_le_mul_of_nonneg_left (compressed_fourth E M) hm
    _ = (m * fourth E) * (hs2 E ^ 2 * eighth M) := by ring
    _ ≤ (16 * a * hs2 E) * (hs2 E ^ 2 * eighth M) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ = 16 * a * hs2 E ^ 3 * eighth M := by ring
    _ ≤ 16 * a * a ^ 3 * eighth M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hE ha 3) (by positivity)) hM
    _ = _ := by ring

/-- The cutoff yields an eighth-power estimate for the pairing, uniform
over the second input and all test matrices. -/
theorem eighth_cut [DecidableEq J] [Nonempty J] (A : Matrix J H ℂ) :
    ∃ Q : Matrix J J ℂ, hs2 (1 - Q) ≤ (Fintype.card J : ℝ) / 16 ∧
      ∀ (B : Matrix J H ℂ) (M : Matrix H H ℂ),
        (Fintype.card J : ℝ) * ((cut A Q B)ᴴ * M).trace.re ^ 8 ≤
          16 * (hs2 A * hs2 B) ^ 4 * eighth M := by
  obtain ⟨Q, hQ, hcost, hnorm, hgram⟩ := gram_cutoff A
  refine ⟨Q, hcost, fun B M => ?_⟩
  have hm : 0 ≤ (Fintype.card J : ℝ) := Nat.cast_nonneg _
  have h := compressed_bound (Q * A) M hm hnorm hgram
  have hcs := pow_le_pow_left₀ (sq_nonneg _) (cut_sq A B Q M hQ) 4
  rw [show 8 = 2 * 4 from rfl, pow_mul]
  apply (mul_le_mul_of_nonneg_left hcs hm).trans
  calc
    _ = hs2 B ^ 4 * ((Fintype.card J : ℝ) * hs2 (Q * A * M) ^ 4) := by ring
    _ ≤ hs2 B ^ 4 * (16 * hs2 A ^ 4 * eighth M) :=
      mul_le_mul_of_nonneg_left h (pow_nonneg (hs2_nonneg B) _)
    _ = _ := by ring

end E17
