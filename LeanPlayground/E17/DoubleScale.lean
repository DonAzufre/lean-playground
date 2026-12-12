module

public import LeanPlayground.E17.DoubleCost
public import LeanPlayground.E17.Compression
public import LeanPlayground.E17.Transport

/-!
# Removing the unit-energy condition from a Bell score bound

The gain and the loss scale by the same product of squared norms.
Zero local maps contribute neither quantity.
-/
@[expose] public noncomputable section
namespace E17.Double
open Matrix
open scoped ComplexOrder

variable {d : ℕ}

private theorem zero_filter {A : FilterMat d} (ha : hs2 A = 0) : A = 0 := by
  have him := (Complex.nonneg_iff.mp
    (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg).2
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (Complex.ext ha him.symm)

private theorem unit_energy {A : FilterMat d} (ha : 0 < hs2 A) :
    hs2 (Real.sqrt (hs2 A)⁻¹ • A) = 1 := by
  have he := Real.mul_self_sqrt (inv_nonneg.mpr ha.le)
  simp only [hs2, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  exact (congrArg (fun x : ℝ => x * hs2 A) he).trans (inv_mul_cancel₀ ha.ne')

private theorem act_scale (A B : FilterMat d) (r s : ℝ) :
    act (r • A) (s • B) (copies d 2) = (r*r*(s*s)) • act A B (copies d 2) := by
  simp only [act, Matrix.kronecker, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
    Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul]
  rw [mul_comm s r, mul_mul_mul_comm r s r s]

theorem scale_bound {c C : ℝ}
    (h : ∀ U V : FilterMat d, hs2 U = 1 → hs2 V = 1 → gain U V ≤ c + C * loss U V)
    (A B : FilterMat d) : gain A B ≤ c * (hs2 A * hs2 B) + C * loss A B := by
  rcases (hs2_nonneg A).eq_or_lt with ha|ha
  · rw [zero_filter ha.symm]
    simp [gain, loss, act, hs2, Matrix.kronecker, overlap]
  rcases (hs2_nonneg B).eq_or_lt with hb|hb
  · rw [zero_filter hb.symm]
    simp [gain, loss, act, hs2, Matrix.kronecker, overlap]
  have hn := h _ _ (unit_energy ha) (unit_energy hb)
  simp only [loss, gain, act_scale, Real.mul_self_sqrt (inv_nonneg.mpr ha.le),
    Real.mul_self_sqrt (inv_nonneg.mpr hb.le), overlap_smul, Matrix.trace_smul, Complex.smul_re,
    smul_eq_mul] at hn
  unfold loss gain
  field_simp at hn
  linarith only [hn]

end E17.Double
