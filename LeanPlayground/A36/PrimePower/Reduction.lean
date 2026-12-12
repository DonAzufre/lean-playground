module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Reducing normalized vectors

The residue of a vector normalized by its largest valuation is supported
exactly on the positions attaining this valuation.
-/

@[expose] public section

namespace A36.PrimePower

open IsLocalRing

variable {K : Type*} [Field K] (V : ValuationSubring K)

/-- Reduce an element in the closed valuation unit ball. -/
noncomputable def reduce (x : K) (h : V.valuation x ≤ 1) : ResidueField V :=
  residue V ⟨x, (V.valuation_le_one_iff x).mp h⟩

theorem reduce_ne_zero_iff (x : K) (h : V.valuation x ≤ 1) :
    reduce V x h ≠ 0 ↔ V.valuation x = 1 :=
  (residue_ne_zero_iff_isUnit _).trans (V.valuation_eq_one_iff _)

variable {ι : Type*} [Fintype ι]

/-- A sum in the maximal ideal reduces to zero, even if some summands are units. -/
theorem reduce_sum_mul_of_lt (f g : ι → K)
    (hf : ∀ i, V.valuation (f i) ≤ 1) (hg : ∀ i, V.valuation (g i) ≤ 1)
    (hs : V.valuation (∑ i, f i * g i) < 1) :
    ∑ i, reduce V (f i) (hf i) * reduce V (g i) (hg i) = 0 := by
  let a : ι → V := fun i => ⟨f i, (V.valuation_le_one_iff _).mp (hf i)⟩
  let b : ι → V := fun i => ⟨g i, (V.valuation_le_one_iff _).mp (hg i)⟩
  have he : V.subtype (∑ i, a i * b i) = ∑ i, f i * g i := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_mul V.subtype (a i) (b i)
  have hz : residue V (∑ i, a i * b i) = 0 := by
    rw [residue_eq_zero_iff, V.valuation_lt_one_iff]
    rw [← he] at hs
    exact hs
  rw [map_sum] at hz
  simp only [map_mul] at hz
  exact hz

theorem reduce_sum_mul_eq_zero (f g : ι → K)
    (hf : ∀ i, V.valuation (f i) ≤ 1) (hg : ∀ i, V.valuation (g i) ≤ 1)
    (hs : ∑ i, f i * g i = 0) :
    ∑ i, reduce V (f i) (hf i) * reduce V (g i) (hg i) = 0 :=
  reduce_sum_mul_of_lt V f g hf hg (by rw [hs, map_zero]; exact zero_lt_one)

end A36.PrimePower
