module

public import LeanPlayground.A36.PrimePower.Normalize
public import LeanPlayground.A36.PrimePower.Specialization
public import Mathlib.Data.Finset.Max

/-! # A transcendental coordinate forces two distinct valuation levels -/

@[expose] public section

namespace A36.PrimePower

open Finset

/-- If a coordinate specializes to zero, a nonempty row with product one
rules out the possibility that the whole vector has constant valuation. -/
theorem distinct_levels {K : Type*} [Field K] {n : ℕ} [NeZero n]
    (V : ValuationSubring K) (z : ZMod n → K) {i : ZMod n}
    (hi : V.valuation (z i) < 1)
    {m : ℕ} (hm : m ≠ 0) (row : ℕ → ZMod n) (hrow : ∏ j ∈ range m, z (row j) = 1) :
    ∃ a b, (∀ j, V.valuation (z a) ≤ V.valuation (z j)) ∧
      (∀ j, V.valuation (z j) ≤ V.valuation (z b)) ∧
      V.valuation (z a) < V.valuation (z b) := by
  let v := fun j => V.valuation (z j)
  obtain ⟨a, _, ha⟩ := univ.exists_min_image v univ_nonempty
  obtain ⟨b, _, hb⟩ := univ.exists_max_image v univ_nonempty
  refine ⟨a, b, fun j => ha j (mem_univ _), fun j => hb j (mem_univ _), ?_⟩
  by_contra! h
  have he (j) : v j = v a := le_antisymm ((hb j (mem_univ _)).trans h) (ha j (mem_univ _))
  have hprod : ∏ j ∈ range m, v (row j) = 1 := by
    unfold v
    rw [← map_prod, hrow, map_one]
  simp only [he, prod_const, card_range] at hprod
  exact (pow_lt_one₀ zero_le ((ha i (mem_univ _)).trans_lt hi) hm).ne hprod

end A36.PrimePower
