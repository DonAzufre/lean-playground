module

public import LeanPlayground.A36.ThreePrime.Fourier
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.RootsOfUnity.Minpoly

/-!
# Permuting Fourier frequencies by cyclotomic automorphisms

An automorphism of the algebraic numbers extends to the complex numbers
by fixing a transcendence basis. Applying its inverse pointwise to an
independent family preserves all spatial zeros and permutes the Fourier
zeros by multiplication by a unit.
-/

@[expose] public section

namespace A36.Flags

open Finset ThreePrime

private theorem extend {K : Type} [Field K] [Algebra K ℂ] (σ : K ≃+* K) :
    ∃ τ : ℂ ≃+* ℂ, ∀ x, τ (algebraMap K ℂ x) = algebraMap K ℂ (σ x) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K ℂ
  let A := Algebra.adjoin K (Set.range (Subtype.val : s → ℂ))
  let : IsAlgClosure A ℂ := { isAlgClosed := inferInstance, isAlgebraic := hs.isAlgebraic }
  let e : MvPolynomial s K ≃ₐ[K] A := hs.1.aevalEquiv
  let ρ := e.symm.toRingEquiv.trans ((MvPolynomial.mapEquiv s σ).trans e.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ ρ, fun x => ?_⟩
  rw [IsScalarTower.algebraMap_apply K A ℂ x, IsAlgClosure.equivOfEquiv_algebraMap,
    IsScalarTower.algebraMap_apply K A ℂ (σ x)]
  change algebraMap A ℂ (e (MvPolynomial.mapEquiv s σ (e.symm (algebraMap K A x)))) = _
  rw [e.symm.commutes, MvPolynomial.mapEquiv_apply]
  change algebraMap A ℂ (e (MvPolynomial.map _ (MvPolynomial.C x))) = _
  rw [MvPolynomial.map_C]
  exact congrArg (algebraMap A ℂ) (e.commutes (σ x))

variable {n : ℕ} [NeZero n]

private theorem primitive (u : (ZMod n)ˣ) :
    ∃ σ : ℂ ≃+* ℂ, σ (character (1 : ZMod n)) =
      character (1 : ZMod n) ^ u.val.val := by
  let K := algebraicClosure ℚ ℂ
  have hp : IsPrimitiveRoot (character (1 : ZMod n)) n := by
    have h (k : ℕ) : character (1 : ZMod n) ^ k = 1 ↔ n ∣ k := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, character_eq_one_iff,
        ZMod.natCast_eq_zero_iff]
    exact ⟨(h n).mpr (dvd_refl _), fun k => (h k).mp⟩
  let ζ : K := ⟨character (1 : ZMod n), mem_algebraicClosure_iff'.mpr
    (hp.isIntegral (NeZero.pos n)).tower_top⟩
  have hz : IsPrimitiveRoot ζ n := by
    have he : IsPrimitiveRoot (K.val ζ) n := hp
    exact he.of_map_of_injective K.val.injective
  have hcop := ZMod.val_coe_unit_coprime u
  have hm : minpoly ℚ ζ = minpoly ℚ (ζ ^ u.val.val) := by
    let : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (hz.isIntegral (NeZero.pos n)),
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ
        ((hz.pow_of_coprime _ hcop).isIntegral (NeZero.pos n)),
      hz.minpoly_eq_pow_coprime hcop]
  obtain ⟨ρ, hρ⟩ := minpoly.exists_algEquiv_of_root' (x := ζ ^ u.val.val)
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) ζ) (by rw [hm, minpoly.aeval])
  obtain ⟨σ,hσ⟩ := extend ρ.toRingEquiv
  refine ⟨σ, ?_⟩
  have h := hσ ζ
  change σ (algebraMap K ℂ ζ) = algebraMap K ℂ (ρ ζ) at h
  rw [hρ, map_pow] at h
  exact h

/-- A complex field automorphism multiplies all Fourier frequencies by
the prescribed unit. No continuity of the automorphism is required. -/
theorem galois_map (u : (ZMod n)ˣ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ (v : ZMod n → ℂ) (j : ZMod n),
      σ (transform (fun k => σ.symm (v k)) j) = transform v (u.val * j) := by
  obtain ⟨σ,hσ⟩ := primitive u
  have h (j : ZMod n) : σ (character j) = character (u.val * j) := by
    have he : character j = character (1 : ZMod n) ^ j.val := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [he, map_pow, hσ, ← pow_mul, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      mul_one, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  refine ⟨σ, fun v j => ?_⟩
  simp only [transform, map_sum, map_mul, RingEquiv.apply_symm_apply, h, mul_assoc]

/-- A simultaneous spatial and Fourier support condition persists when
only the frequency labels are multiplied by a unit. -/
theorem galois {ι : Type} [Fintype ι] (S T : Finset (ZMod n))
    (f : ι → ZMod n → ℂ) (hli : LinearIndependent ℂ f)
    (he : ∀ i j, f i (-j) = f i j)
    (hs : ∀ i j, f i j ≠ 0 → j ∈ S)
    (ht : ∀ i j, transform (f i) j ≠ 0 → j ∈ T) (u : (ZMod n)ˣ) :
    ∃ g : ι → ZMod n → ℂ, LinearIndependent ℂ g ∧
      (∀ i j, g i (-j) = g i j) ∧ (∀ i j, g i j ≠ 0 → j ∈ S) ∧
      (∀ i j, transform (g i) j ≠ 0 → u.val * j ∈ T) := by
  obtain ⟨σ,hσ⟩ := galois_map u
  refine ⟨fun i j => σ.symm (f i j), ?_, fun i j => congrArg σ.symm (he i j), ?_, ?_⟩
  · refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
    have h : ∑ j, σ (c j) • f j = 0 := by
      funext x
      have h' := congrArg σ (congrFun hc x)
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, map_sum,
        map_mul, RingEquiv.apply_symm_apply, map_zero] using h'
    exact σ.injective (((Fintype.linearIndependent_iff.mp hli) _ h i).trans (map_zero σ).symm)
  · exact fun i j hij => hs i j (fun h => hij ((congrArg σ.symm h).trans (map_zero _)))
  · intro i j hij
    apply ht
    rw [← hσ]
    exact fun h => hij (σ.injective (h.trans (map_zero σ).symm))

end A36.Flags
