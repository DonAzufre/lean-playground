module

public import LeanPlayground.A36.Cycle65.Minor

/-!
# Joint obstruction for the two extreme levels of the 65-cycle

Both levels have a wide slice with at least eight occupied frequencies.
Those slices cannot be at the same mode, because two disjoint subsets of
a thirteen-element set cannot both contain eight elements. When the wide
modes differ, the two narrow slices give the minor obstruction.
-/

@[expose] public section

namespace A36.Cycle65

open Finset
open scoped Classical

variable {K : Type*} [Field K]

/-- The two possibilities for the narrow slice, together with the
total weight on representatives of the two opposite mode pairs. -/
def Narrow (w u : K) (F : ZMod 5 → ZMod 13 → K) : Prop :=
  ((Relation (freq w u F 1) (freq w u F 2) ∧ weight (freq w u F 2) ≤ 4) ∨
    (Relation (freq w u F 2) (freq w u F 1) ∧ weight (freq w u F 1) ≤ 4)) ∧
  weight (freq w u F 1) + weight (freq w u F 2) = 12

private theorem disjoint_weight (x y : ZMod 13 → K)
    (hd : ∀ i, x i ≠ 0 → y i ≠ 0 → False) : weight x + weight y ≤ 13 := by
  let S := ({i | x i ≠ 0} : Finset (ZMod 13))
  let T := ({i | y i ≠ 0} : Finset (ZMod 13))
  have h : Disjoint S T := disjoint_left.mpr fun i hx hy =>
    hd i (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have hle := card_le_univ (S ∪ T)
  rw [card_union_of_disjoint h, ZMod.card] at hle
  exact hle

/-- No common choice of the two roots admits both extreme levels. -/
theorem joint [CharZero K] (w u : K) (F G : ZMod 5 → ZMod 13 → K)
    (hf : Narrow w u F) (hg : Narrow w u G)
    (hdis : ∀ l i, freq w u F l i ≠ 0 → freq w u G l i ≠ 0 → False) : False := by
  obtain ⟨hF, ht⟩ := hf
  obtain ⟨hG, hs⟩ := hg
  rcases hF with ⟨hf, h2⟩ | ⟨hf, h1⟩ <;> rcases hG with ⟨hg, k2⟩ | ⟨hg, k1⟩
  · have := disjoint_weight _ _ (hdis 1)
    omega
  · rw [add_comm] at hs
    exact paired _ _ _ _ hf hg h2 k1 ht hs
      (fun i h => not_ne_iff.mp (hdis 1 i h))
      (fun i h => not_ne_iff.mp (fun e => hdis 2 i e h))
  · rw [add_comm] at ht
    exact paired _ _ _ _ hf hg h1 k2 ht hs
      (fun i h => not_ne_iff.mp (hdis 2 i h))
      (fun i h => not_ne_iff.mp (fun e => hdis 1 i e h))
  · have := disjoint_weight _ _ (hdis 2)
    omega

end A36.Cycle65
