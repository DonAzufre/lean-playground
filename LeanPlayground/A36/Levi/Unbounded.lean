module

public import LeanPlayground.A36.Levi.Locus
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Unbounded points in a principal open subset

Extend the selected transcendental coordinate to a transcendence basis
over the algebraic numbers. Translating the polynomial generators by a
natural number gives an automorphism of the generated algebra. It extends
to the algebraic closure and preserves both relations and nonvanishing.
-/

@[expose] public noncomputable section

namespace A36.Levi

open MvPolynomial

private def shift (ι : Type) (N : ℕ) : MvPolynomial ι Coeff ≃ₐ[Coeff] MvPolynomial ι Coeff :=
  AlgEquiv.ofAlgHom
    (aeval fun i => X i + (N : MvPolynomial ι Coeff))
    (aeval fun i => X i - (N : MvPolynomial ι Coeff))
    (by apply MvPolynomial.algHom_ext; intro i; simp)
    (by apply MvPolynomial.algHom_ext; intro i; simp)

private theorem shift_point {a : ℂ} (ha : Transcendental ℚ a) (N : ℕ) :
    ∃ σ : ℂ ≃+* ℂ, (∀ b : Coeff, σ (algebraMap Coeff ℂ b) = algebraMap Coeff ℂ b) ∧
      σ a = a + N := by
  have ha' : Transcendental Coeff a :=
    fun h => ha (isIntegral_trans a h.isIntegral).isAlgebraic
  have hs : AlgebraicIndepOn Coeff id ({a} : Set ℂ) :=
    (algebraicIndependent_singleton_iff (⟨a,rfl⟩ : ({a} : Set ℂ))).mpr ha'
  obtain ⟨s,hs',h⟩ := exists_isTranscendenceBasis_superset hs
  let A := Algebra.adjoin Coeff (Set.range (Subtype.val : s → ℂ))
  let : IsAlgClosure A ℂ := {isAlgClosed := inferInstance, isAlgebraic := h.isAlgebraic}
  let e : MvPolynomial s Coeff ≃ₐ[Coeff] A := h.1.aevalEquiv
  let ρ := e.symm.trans ((shift s N).trans e)
  let σ := IsAlgClosure.equivOfEquiv ℂ ℂ ρ.toRingEquiv
  have he (b : A) : σ (algebraMap A ℂ b) = algebraMap A ℂ (ρ b) :=
    IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ ρ.toRingEquiv b
  refine ⟨σ,fun b => ?_,?_⟩
  · rw [IsScalarTower.algebraMap_apply Coeff A ℂ b, he, ρ.commutes]
  · let i : s := ⟨a, hs' (Set.mem_singleton a)⟩
    have hi : algebraMap A ℂ (e (X i)) = a := by
      rw [show algebraMap A ℂ (e (X i)) = _ from h.1.algebraMap_aevalEquiv _, aeval_X]
    have hρ : ρ (e (X i)) = e (X i) + N := by
      simp only [ρ, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
      change e (aeval (fun j => X j + (N : MvPolynomial s Coeff)) (X i)) = _
      rw [aeval_X, map_add, map_natCast]
    simpa only [hi, hρ, map_add, map_natCast] using he (e (X i))

/-- Every transcendental coordinate is unbounded on the locus, even
after requiring a fixed polynomial nonzero at the initial point to
remain nonzero. -/
theorem unbounded {ι : Type} (z : ι → ℂ) (i : ι) (hi : Transcendental ℚ (z i))
    (D : MvPolynomial ι Coeff) (hD : aeval z D ≠ 0) (B : ℝ) :
    ∃ x ∈ locus z, aeval x D ≠ 0 ∧ B < ‖x i‖ := by
  obtain ⟨N,hN⟩ := exists_nat_gt (B + ‖z i‖)
  obtain ⟨σ,hσ,hz⟩ := shift_point hi N
  let x := σ ∘ z
  have hev (P : MvPolynomial ι Coeff) : aeval x P = σ (aeval z P) := by
    induction P using MvPolynomial.induction_on with
    | C b => rw [aeval_C, aeval_C, hσ]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a i ha => rw [map_mul, map_mul, map_mul, aeval_X, aeval_X, ha]; rfl
  refine ⟨x,fun P hP => ?_,?_,?_⟩
  · rw [hev, mem_ideal.mp hP, map_zero]
  · rw [hev, ne_eq, σ.map_eq_zero_iff]
    exact hD
  · have h := norm_sub_norm_le (N : ℂ) (-z i)
    rw [Complex.norm_natCast, norm_neg, sub_neg_eq_add, add_comm] at h
    change B < ‖σ (z i)‖
    rw [hz]
    exact (lt_sub_iff_add_lt.mpr hN).trans_le h

end A36.Levi
