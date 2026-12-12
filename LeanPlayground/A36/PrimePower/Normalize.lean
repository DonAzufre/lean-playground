module

public import LeanPlayground.A36.PrimePower.Reduction
public import Mathlib.Data.ZMod.Basic

/-!
# Extreme valuation levels give disjoint factors

Dividing by a maximal coordinate and taking the reciprocal relative to a
minimal coordinate produces two integral vectors. The correlations at
nonzero shifts vanish before and after reduction. At shift zero each
product vanishes because its factors are supported on opposite extremes.
-/

@[expose] public section

namespace A36.PrimePower

/-- The two extremal supports carry vectors with zero cyclic convolution. -/
theorem normalize {K : Type*} [Field K] {n : ℕ} [NeZero n]
    (V : ValuationSubring K) (z : ZMod n → K)
    (hz : ∀ j, z j ≠ 0) (hs : ∀ j, z (-j) = z j)
    (hc : ∀ r, r ≠ 0 → ∑ j, z (j + r) / z j = 0)
    (a b : ZMod n)
    (ha : ∀ j, V.valuation (z a) ≤ V.valuation (z j))
    (hb : ∀ j, V.valuation (z j) ≤ V.valuation (z b))
    (hlt : V.valuation (z a) < V.valuation (z b)) :
    ∃ f g : ZMod n → IsLocalRing.ResidueField V,
      (∀ j, f j ≠ 0 ↔ V.valuation (z j) = V.valuation (z b)) ∧
      (∀ j, g j ≠ 0 ↔ V.valuation (z j) = V.valuation (z a)) ∧
      (∀ j, f (-j) = f j) ∧ (∀ j, g (-j) = g j) ∧
      (∀ r, ∑ j, f (j + r) * g (-j) = 0) := by
  have hv (j) := V.valuation.pos_iff.mpr (hz j)
  have hf (j) : V.valuation (z j / z b) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (hv b)]
    exact hb j
  have hg (j) : V.valuation (z a / z j) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (hv j)]
    exact ha j
  let f := fun j => reduce V (z j / z b) (hf j)
  let g := fun j => reduce V (z a / z j) (hg j)
  have hf' (j) : f j ≠ 0 ↔ V.valuation (z j) = V.valuation (z b) := by
    dsimp only [f]
    rw [reduce_ne_zero_iff, Valuation.map_div,
      div_eq_one_iff_eq (hv b).ne']
  have hg' (j) : g j ≠ 0 ↔ V.valuation (z j) = V.valuation (z a) := by
    dsimp only [g]
    rw [reduce_ne_zero_iff, Valuation.map_div,
      div_eq_one_iff_eq (hv j).ne', eq_comm]
  have hsymmF (j) : f (-j) = f j := by
    apply congrArg (IsLocalRing.residue V)
    apply Subtype.ext
    exact congrArg (fun c => c / z b) (hs j)
  have hsymmG (j) : g (-j) = g j := by
    apply congrArg (IsLocalRing.residue V)
    apply Subtype.ext
    exact congrArg (fun c => z a / c) (hs j)
  refine ⟨f, g, hf', hg', hsymmF, hsymmG, fun r => ?_⟩
  by_cases hr : r = 0
  · subst r
    apply Finset.sum_eq_zero
    intro j _
    rw [add_zero]
    by_cases h : f j = 0
    · rw [h, zero_mul]
    have hgj : g (-j) = 0 := by
      by_contra h'
      have he := (hg' (-j)).mp h'
      rw [hs j, (hf' j).mp h] at he
      exact hlt.ne he.symm
    rw [hgj, mul_zero]
  · apply reduce_sum_mul_eq_zero V (fun j => z (j + r) / z b) (fun j => z a / z (-j))
      (fun j => hf (j + r)) (fun j => hg (-j))
    calc
      _ = z a / z b * ∑ j, z (j + r) / z j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hs j, div_mul_div_comm, div_mul_div_comm, mul_comm (z (j + r))]
      _ = 0 := by rw [hc r hr, mul_zero]

end A36.PrimePower
