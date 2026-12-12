module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Smooth.Field
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Basic.Complex.Basic

/-!
# Prescribing derivations on algebraically independent coordinates

Map a generator to itself plus its requested derivative times a square-zero
variable. Formal smoothness extends this map to the entire complex field.
Its second component satisfies the Leibniz rule.
-/

@[expose] public section

namespace A36.Tangent

open TrivSqZeroExt MvPolynomial

private abbrev Dual := TrivSqZeroExt ℂ ℂ

private noncomputable def extract (f : ℂ →+* Dual) (hf : ∀ z, (f z).fst = z) :
    Derivation ℚ ℂ ℂ where
  toFun z := (f z).snd
  map_add' x y := by rw [map_add, snd_add]
  map_smul' a x := by rw [map_rat_smul, snd_smul, RingHom.id_apply]
  map_one_eq_zero' := by
    change (f 1).snd = 0
    rw [map_one, snd_one]
  leibniz' x y := by
    change (f (x * y)).snd = x • (f y).snd + y • (f x).snd
    rw [map_mul, snd_mul, hf, hf, op_smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_comm y]

private theorem smooth_field (K : Type) [Field K] [CharZero K] [Algebra K ℂ] :
    Algebra.FormallySmooth K ℂ := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' K ℂ
  have := hx.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hx.1

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem smooth_adjoin (S : Set ℂ) :
    Algebra.FormallySmooth (Algebra.adjoin ℚ S) ℂ := by
  have : Algebra.FormallySmooth (Algebra.adjoin ℚ S) (IntermediateField.adjoin ℚ S) :=
    .of_isLocalization (nonZeroDivisors _)
  have := smooth_field (IntermediateField.adjoin ℚ S)
  exact .comp _ (IntermediateField.adjoin ℚ S) _

private theorem extend (R : Type) [CommRing R] [Algebra R ℂ] [Algebra.FormallySmooth R ℂ]
    (f : R →+* Dual) (hf : ∀ r, (f r).fst = algebraMap R ℂ r) :
    ∃ D : Derivation ℚ ℂ ℂ, ∀ r, D (algebraMap R ℂ r) = (f r).snd := by
  let : Algebra R Dual := f.toAlgebra
  let g : Dual →ₐ[R] ℂ := { (fstHom ℂ ℂ ℂ).toRingHom with commutes' := hf }
  have hg : Function.Surjective g := fun z => ⟨inl z, rfl⟩
  have hnil : IsNilpotent (RingHom.ker g) := ⟨2, kerIdeal_sq ℂ ℂ⟩
  let F := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R ℂ) g hg hnil
  have hF (x : ℂ) : g (F x) = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id R ℂ) g hg hnil x
  refine ⟨extract F.toRingHom hF, fun r => ?_⟩
  change (F (algebraMap R ℂ r)).snd = _
  rw [F.commutes]
  rfl

/-- A rational derivation of the complex numbers can take arbitrary
prescribed values on an algebraically independent family. -/
theorem prescribe {ι : Type} {v : ι → ℂ} (h : AlgebraicIndependent ℚ v) (y : ι → ℂ) :
    ∃ D : Derivation ℚ ℂ ℂ, ∀ i, D (v i) = y i := by
  let R := Algebra.adjoin ℚ (Set.range v)
  let u : ι → Dual := fun i => ⟨v i, y i⟩
  let f : R →ₐ[ℚ] Dual := (aeval u).comp h.aevalEquiv.symm.toAlgHom
  have hf : ∀ r, (f r).fst = algebraMap R ℂ r := by
    have hproj : (fstHom ℚ ℂ ℂ).comp (aeval u) =
        (aeval v : MvPolynomial ι ℚ →ₐ[ℚ] ℂ) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, aeval_X, aeval_X]
      rfl
    intro r
    obtain ⟨p, rfl⟩ := h.aevalEquiv.surjective r
    change (fstHom ℚ ℂ ℂ) (f (h.aevalEquiv p)) = _
    rw [h.algebraMap_aevalEquiv]
    simp only [f, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
    exact DFunLike.congr_fun hproj p
  have : Algebra.FormallySmooth R ℂ := smooth_adjoin _
  obtain ⟨D, hD⟩ := extend R f.toRingHom hf
  refine ⟨D, fun i => ?_⟩
  have hi := hD (h.aevalEquiv (X i))
  rw [h.algebraMap_aevalEquiv, aeval_X] at hi
  change D (v i) = (u i).snd
  simpa only [f, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply, aeval_X] using hi

end A36.Tangent
