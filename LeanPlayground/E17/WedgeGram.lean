module

public import LeanPlayground.E17.WedgeMetric

/-! # Equality of the Gram forms up to a positive scalar -/

@[expose] public noncomputable section
namespace E17.Wedge
open Matrix
open scoped ComplexOrder

variable {H K : Type} [Fintype H] [Fintype K]

theorem quadratic_zero {M : Matrix H H ℂ}
    (h : ∀ u, star u ⬝ᵥ M *ᵥ u = 0) : M = 0 := by
  classical
  have skew (u v : H → ℂ) : star u ⬝ᵥ M *ᵥ v + star v ⬝ᵥ M *ᵥ u = 0 := by
    have hs := h (u + v)
    simp only [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
      h, zero_add, add_zero] at hs
    rwa [add_comm]
  have hz (u v : H → ℂ) : star u ⬝ᵥ M *ᵥ v = 0 := by
    have hi := skew u (Complex.I • v)
    rw [Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct, Complex.star_def,
      Complex.conj_I, smul_eq_mul, smul_eq_mul] at hi
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination Complex.I / 2 * skew u v + hi / 2
  ext i j
  simpa only [Pi.star_single, star_one, single_dotProduct, one_mul, Matrix.mulVec,
    dotProduct_single, mul_one, Matrix.zero_apply] using hz (Pi.single i 1) (Pi.single j 1)

theorem complex_length (v : H → ℂ) : (sqLen v : ℂ) = star v ⬝ᵥ v := by
  apply Complex.ext
  · exact Complex.ofReal_re _
  · exact (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg v)).2

theorem length_pos {v : H → ℂ} (hv : v ≠ 0) : 0 < sqLen v := by
  refine lt_of_le_of_ne (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg v)).1 ?_
  intro hz
  apply hv
  rw [← dotProduct_star_self_eq_zero, ← complex_length, ← hz, Complex.ofReal_zero]

theorem gram_length (C : Matrix H K ℂ) (u : K → ℂ) :
    star u ⬝ᵥ (Cᴴ * C) *ᵥ u = (sqLen (C *ᵥ u) : ℂ) := by
  rw [complex_length, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

theorem Fit.gram {C : Matrix H (Fin 3) ℂ} {D : Matrix K (Fin 3) ℂ} (h : Fit C D)
    (hc : C ≠ 0) (hd : D ≠ 0) : ∃ t : ℝ, 0 < t ∧ Cᴴ * C = (t : ℂ) • (Dᴴ * D) := by
  have hv : ∃ v, D *ᵥ v ≠ 0 := by
    by_contra! hz
    exact hd (Matrix.ext_of_mulVec_single fun i => by rw [hz, Matrix.zero_mulVec])
  obtain ⟨v,hv⟩ := hv
  have he := ((h.1.resolve_left hc).resolve_left hd).1
  have hp := length_pos hv
  refine ⟨sqLen (C *ᵥ v) / sqLen (D *ᵥ v), div_pos (length_pos (mt (he v).mp hv)) hp, ?_⟩
  apply sub_eq_zero.mp
  apply quadratic_zero
  intro u
  have hh : sqLen (C *ᵥ u) = sqLen (C *ᵥ v) / sqLen (D *ᵥ v) * sqLen (D *ᵥ u) := by
    rw [div_mul_eq_mul_div, eq_div_iff hp.ne', h.2]
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, gram_length,
    gram_length, smul_eq_mul, ← Complex.ofReal_mul, hh, sub_self]

end E17.Wedge
