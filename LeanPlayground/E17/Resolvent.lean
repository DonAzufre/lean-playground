module

public import LeanPlayground.E17.Forms

/-!
# A Hilbert–Schmidt cutoff

For a rectangular matrix `A`, attenuate its large singular values by left
multiplication with the resolvent of `A * Aᴴ`. The estimates below use only
positive matrices and cyclicity of the trace.
-/

@[expose] public noncomputable section
namespace E17

open Matrix
open scoped ComplexOrder

variable {H J : Type} [Fintype H] [Fintype J] [DecidableEq J]

/-- A bound on the scaled output Gram matrix controls the fourth moment. -/
theorem fourth_le_of_gram (B : Matrix J H ℂ) (r t : ℝ)
    (h : (r • (1 : Matrix J J ℂ) - t • (B * Bᴴ)).PosSemidef) :
    t * fourth B ≤ r * hs2 B := by
  have hpos := (Complex.nonneg_iff.mp (h.conjTranspose_mul_mul_same B).trace_nonneg).1
  rw [Matrix.trace_mul_cycle, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Complex.sub_re, Complex.smul_re,
    Complex.smul_re, smul_eq_mul, smul_eq_mul, Matrix.trace_mul_comm B Bᴴ] at hpos
  rw [fourth, hs2, (Matrix.posSemidef_self_mul_conjTranspose B).isHermitian.eq]
  exact sub_nonneg.mp hpos

/-- With `X = A * Aᴴ`, the resolvent identity reads `t • (Q * X) = 1 - Q`.
The first two bounds follow by expanding the nonnegative traces of
`(1 - Q) * X * (1 - Q)` and `(1 - Q)²`. -/
private theorem cutoff_bounds (A : Matrix J H ℂ) (X Q : Matrix J J ℂ)
    (hX : X = A * Aᴴ) {t : ℝ} (ht : 0 < t) (hq : Q.PosSemidef)
    (he : t • (Q * X) = 1 - Q) :
    hs2 (1 - Q) ≤ t * hs2 A ∧ hs2 (Q * A) ≤ hs2 A ∧
      (1 - t • ((Q * A) * (Q * A)ᴴ)).PosSemidef := by
  have hx : X.PosSemidef := hX.symm ▸ Matrix.posSemidef_self_mul_conjTranspose A
  have hR : (1 - Q)ᴴ = 1 - Q := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hq.isHermitian.eq]
  have hs := Matrix.posSemidef_self_mul_conjTranspose (1 - Q)
  rw [hR] at hs
  have hdiff : hs2 (1 - Q) = t * ((Q * X).trace.re - (Q * X * Q).trace.re) := by
    have hmul := congrArg (fun M : Matrix J J ℂ => M * (1 - Q)) he
    rw [hs2, hR, ← hmul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.trace_smul, Matrix.trace_sub, Complex.smul_re, smul_eq_mul, Complex.sub_re]
  have hdiff₀ : 0 ≤ hs2 (1 - Q) := by
    rw [hs2, hR]
    exact (Complex.nonneg_iff.mp hs.trace_nonneg).1
  have hdecr : (Q * X * Q).trace.re ≤ (Q * X).trace.re := by
    rw [hdiff] at hdiff₀
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hdiff₀ ht)
  have hinput : (Q * X).trace.re ≤ X.trace.re := by
    have h := (Complex.nonneg_iff.mp (hx.mul_mul_conjTranspose_same (1 - Q)).trace_nonneg).1
    rw [hR, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_mul_comm X Q, Complex.sub_re, Complex.sub_re, Complex.sub_re] at h
    linarith only [h, hdecr]
  have hin : hs2 A = X.trace.re := by rw [hs2, Matrix.trace_mul_comm, hX]
  have hout : (Q * A) * (Q * A)ᴴ = Q * X * Q := by
    rw [Matrix.conjTranspose_mul, hq.isHermitian.eq, ← Matrix.mul_assoc, Matrix.mul_assoc Q A, hX]
  constructor
  · have hy := (Complex.nonneg_iff.mp (Matrix.posSemidef_self_mul_conjTranspose
      (Q * A)).trace_nonneg).1
    rw [hout] at hy
    rw [hdiff, hin]
    exact mul_le_mul_of_nonneg_left ((sub_le_self _ hy).trans hinput) ht.le
  · constructor
    · rw [hs2, Matrix.trace_mul_comm, hout, hin]
      exact hdecr.trans hinput
    · rw [hout, ← Matrix.smul_mul, he]
      have h := hq.add hs
      rw [Matrix.mul_sub, Matrix.mul_one, ← add_sub_assoc, add_sub_cancel] at h
      exact h

theorem resolvent_bounds (A : Matrix J H ℂ) {t : ℝ} (ht : 0 < t) :
    ∃ Q : Matrix J J ℂ, Q.IsHermitian ∧ hs2 (1 - Q) ≤ t * hs2 A ∧ hs2 (Q * A) ≤ hs2 A ∧
      (1 - t • ((Q * A) * (Q * A)ᴴ)).PosSemidef := by
  let X := A * Aᴴ
  have hx : X.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose A
  have hp : (1 + t • X).PosDef := Matrix.PosDef.one.add_posSemidef (hx.smul ht.le)
  refine ⟨_, hp.inv.isHermitian, cutoff_bounds A X _ rfl ht hp.inv.posSemidef ?_⟩
  have hmul := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit)
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul] at hmul
  exact eq_sub_of_add_eq' hmul

/-- A Hermitian cutoff whose output Gram matrix is bounded by a scalar
multiple of the identity. Scaling first includes the case `A = 0`. -/
theorem gram_cutoff_at (A : Matrix J H ℂ) {m : ℝ} (hm : 0 < m) :
    ∃ Q : Matrix J J ℂ, Q.IsHermitian ∧ hs2 (1 - Q) ≤ m / 16 ∧
      hs2 (Q * A) ≤ hs2 A ∧ ((16 * hs2 A) • (1 : Matrix J J ℂ) -
        m • ((Q * A) * (Q * A)ᴴ)).PosSemidef := by
  by_cases h : A = 0
  · refine ⟨1, Matrix.isHermitian_one, ?_, by simp, ?_⟩
    · simpa [hs2] using div_nonneg hm.le (by norm_num : (0 : ℝ) ≤ 16)
    · simp [h, hs2, Matrix.PosSemidef.zero]
  have ha : 0 < hs2 A := by
    obtain ⟨h₀, h₁⟩ := Complex.nonneg_iff.mp
      (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg
    exact h₀.lt_of_ne fun he => h (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
      (Complex.ext he.symm h₁.symm))
  let t := m / (16 * hs2 A)
  have ht : 0 < t := by unfold t; positivity
  have he : t * (16 * hs2 A) = m :=
    div_mul_cancel₀ _ (by positivity)
  obtain ⟨Q, hQ, hcost, hnorm, hgram⟩ := resolvent_bounds A ht
  refine ⟨Q, hQ, hcost.trans ?_, hnorm, ?_⟩
  · linarith only [he]
  · have h := hgram.smul (by positivity : 0 ≤ 16 * hs2 A)
    rw [smul_sub, smul_smul, mul_comm _ t, he] at h
    exact h

theorem gram_cutoff [Nonempty J] (A : Matrix J H ℂ) :
    ∃ Q : Matrix J J ℂ, Q.IsHermitian ∧ hs2 (1 - Q) ≤ (Fintype.card J : ℝ) / 16 ∧
      hs2 (Q * A) ≤ hs2 A ∧ ((16 * hs2 A) • (1 : Matrix J J ℂ) -
        (Fintype.card J : ℝ) • ((Q * A) * (Q * A)ᴴ)).PosSemidef :=
  gram_cutoff_at A (Nat.cast_pos.mpr Fintype.card_pos)

/-- A cutoff with small squared Hilbert–Schmidt cost and a fourth-moment
bound uniform in the input dimension. -/
theorem cutoff [Nonempty J] (A : Matrix J H ℂ) :
    ∃ Q : Matrix J J ℂ, hs2 (1 - Q) ≤ (Fintype.card J : ℝ) / 16 ∧
      (Fintype.card J : ℝ) * fourth (Q * A) ≤ 16 * (hs2 A)^2 := by
  obtain ⟨Q, _, hcost, hnorm, hgram⟩ := gram_cutoff A
  refine ⟨Q, hcost, (fourth_le_of_gram _ _ _ hgram).trans ?_⟩
  have ha := (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg).1
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hnorm (mul_nonneg (by norm_num) ha)

end E17
