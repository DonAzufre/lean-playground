module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# A valuation retaining a specified residue rank

Dominate the localization at a prime ideal by a valuation ring of the ambient
field. The contraction of the maximal ideal is exactly the given prime, so
the quotient embeds into the residue field. We can therefore choose independent
coordinates among the original generators and keep them independent there.
-/

@[expose] public section

namespace A36.Flags

open IsLocalRing

private theorem dominate (A : Subring ℂ) (P : Ideal A) [P.IsPrime] :
    ∃ (V : ValuationSubring ℂ) (h : A ≤ V.toSubring),
      ∀ a : A, residue V (Subring.inclusion h a) = 0 ↔ a ∈ P := by
  obtain ⟨V,hV⟩ := (LocalSubring.ofPrime A P).exists_le_valuationSubring
  refine ⟨V, (LocalSubring.le_ofPrime A P).trans hV.1, ?_⟩
  intro a
  let R := (LocalSubring.ofPrime A P).toSubring
  let f : R →+* V := Subring.inclusion hV.1
  have : IsLocalHom f := hV.2
  rw [residue_eq_zero_iff]
  change algebraMap A R a ∈ (maximalIdeal V).comap f ↔ _
  rw [maximalIdeal_comap]
  exact IsLocalization.AtPrime.to_map_mem_maximal_iff R P a

private theorem independent_generators {ι : Type} {r : ℕ} {R : Type} [CommRing R]
    [Algebra ℚ R] [IsDomain R] (y : ι → R)
    (hy : ∀ a : R, a ∈ Algebra.adjoin ℚ (Set.range y))
    (hr : (r : Cardinal) ≤ Algebra.trdeg ℚ R) :
    ∃ s : Fin r → ι, AlgebraicIndependent ℚ (fun i => y (s i)) := by
  let B := Algebra.adjoin ℚ (Set.range y)
  have : Algebra.IsAlgebraic B R := by
    constructor
    intro a
    exact isAlgebraic_algebraMap (⟨a,hy a⟩ : B)
  obtain ⟨S,hS,hbasis⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range y)
  rw [← hbasis.cardinalMk_eq_trdeg, ← Cardinal.mk_fin] at hr
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hr
  choose s hs using fun i : Fin r => hS (e i).property
  refine ⟨s, ?_⟩
  simp_rw [hs]
  exact hbasis.1.comp e e.injective

private theorem quotient_generated {ι : Type} (x : ι → ℂ)
    (A : Subalgebra ℚ ℂ) (hA : A = Algebra.adjoin ℚ (Set.range x)) (P : Ideal A)
    (hx : ∀ i, x i ∈ A) :
    ∀ a : A ⧸ P, a ∈ Algebra.adjoin ℚ
      (Set.range (fun i => Ideal.Quotient.mk P (⟨x i,hx i⟩ : A))) := by
  let π := Ideal.Quotient.mkₐ ℚ P
  let B := Algebra.adjoin ℚ (Set.range (fun i => π (⟨x i,hx i⟩ : A)))
  intro a
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℚ P a
  have hz : (z : ℂ) ∈ Algebra.adjoin ℚ (Set.range x) := hA ▸ z.property
  refine Algebra.adjoin_induction
    (p := fun c _ => ∀ hc : c ∈ A, π (⟨c,hc⟩ : A) ∈ B) ?_ ?_ ?_ ?_ hz z.property
  · rintro _ ⟨i,rfl⟩ _
    exact Algebra.subset_adjoin (Set.mem_range_self i)
  · intro q _
    change π (algebraMap ℚ A q) ∈ B
    rw [π.commutes]
    exact B.algebraMap_mem q
  · intro c d hc hd h₁ h₂ _
    have h₁' : c ∈ A := hA.symm ▸ hc
    have h₂' : d ∈ A := hA.symm ▸ hd
    change π ((⟨c,h₁'⟩ : A) + ⟨d,h₂'⟩) ∈ B
    rw [map_add]
    exact B.add_mem (h₁ h₁') (h₂ h₂')
  · intro c d hc hd h₁ h₂ _
    have h₁' : c ∈ A := hA.symm ▸ hc
    have h₂' : d ∈ A := hA.symm ▸ hd
    change π ((⟨c,h₁'⟩ : A) * ⟨d,h₂'⟩) ∈ B
    rw [map_mul]
    exact B.mul_mem (h₁ h₁') (h₂ h₂')

/-- Place all coordinates in a valuation ring, send the prime to the maximal
ideal, and retain independent residues of the specified rank. -/
theorem residue_rank {ι : Type} [Fintype ι] (x : ι → ℂ) {r : ℕ}
    (A : Subalgebra ℚ ℂ) (hA : A = Algebra.adjoin ℚ (Set.range x))
    (P : Ideal A) (hp : P.IsPrime) (hr : (r : Cardinal) ≤ Algebra.trdeg ℚ (A ⧸ P)) :
    ∃ (V : ValuationSubring ℂ) (_ : CharZero (ResidueField V))
      (hx : ∀ i, x i ∈ V) (s : Fin r → ι),
      (∀ a ∈ P, V.valuation (a : ℂ) < 1) ∧
      AlgebraicIndependent ℚ (fun i => residue V (⟨x (s i), hx (s i)⟩ : V)) := by
  have hax (i : ι) : x i ∈ A := hA.symm ▸ Algebra.subset_adjoin (Set.mem_range_self i)
  obtain ⟨s,hs⟩ := independent_generators _ (quotient_generated x A hA P hax) hr
  obtain ⟨V,hV,h⟩ := dominate A.toSubring P
  let f : A →+* ResidueField V := (residue V).comp (Subring.inclusion hV)
  have hchar : CharZero (ResidueField V) := by
    let g := f.comp (algebraMap ℚ A)
    refine ⟨fun m n he => Nat.cast_injective (R := ℚ) (g.injective ?_)⟩
    rwa [map_natCast, map_natCast]
  let g := Ideal.Quotient.liftₐ P f.toRatAlgHom (fun a ha => (h a).mpr ha)
  have hinj : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((h b).mp ha)
  refine ⟨V,hchar,fun i => hV (hax i),s,?_,hs.map (f := g) hinj.injOn⟩
  intro a ha
  exact V.mem_nonunits_iff.mp (V.coe_mem_nonunits_iff.mpr
    ((residue_eq_zero_iff _).mp ((h a).mpr ha)))

end A36.Flags
