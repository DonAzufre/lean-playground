module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Specializing a transcendental element

Evaluation at zero modulo `p` on `ℤ[x]` defines a proper ideal. A valuation
ring dominating the corresponding local ring makes both `p` and `x` vanish
in its residue field. No analytic absolute value on the ambient field is used.
-/

@[expose] public section

namespace A36.PrimePower

open Algebra IsLocalRing

/-- Choose a residue field in which the chosen transcendental element vanishes. -/
theorem specialize {K : Type*} [Field K] [CharZero K] {p : ℕ} [Fact p.Prime]
    {x : K} (hx : Transcendental ℚ x) :
    ∃ V : ValuationSubring K, CharP (ResidueField V) p ∧ V.valuation x < 1 := by
  have hx' : Transcendental ℤ x := hx.restrictScalars (Int.cast_injective (α := ℚ))
  let f : ℤ[x] →ₐ[ℤ] ZMod p := adjoin.evalOfTranscendental x hx' 0
  have hx0 : (x : ℤ[x]) ∈ RingHom.ker f := by
    rw [RingHom.mem_ker]
    rw [← Polynomial.aeval_X (R := ℤ) (x : ℤ[x])]
    exact (adjoin.evalOfTranscendental_aeval x hx' (0 : ZMod p)).trans (Polynomial.aeval_X _)
  have hp0 : (p : ℤ[x]) ∈ RingHom.ker f := by
    rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
  obtain ⟨V, _, hV⟩ := Ideal.image_subset_nonunits_valuationSubring
    (A := (ℤ[x]).toSubring) _ (RingHom.ker_ne_top f)
  refine ⟨V, ?_, V.mem_nonunits_iff.mp (hV ⟨_, hx0, rfl⟩)⟩
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
  rw [← map_natCast (residue V), residue_eq_zero_iff, ← V.coe_mem_nonunits_iff]
  exact hV ⟨_, hp0, rfl⟩

end A36.PrimePower
