module

public import LeanPlayground.A36.Cycle35.Support

/-!
# The double slice of size six

The five-row bound rules out singleton columns. Two distinct nonempty
column supports cannot overlap, since the complement of one would then
hit the other exactly once without covering all columns. Thus every active
row belongs to a disjoint pair. The three-row bound forces all five rows
to be active, which is impossible.
-/

@[expose] public section

namespace A36.Cycle35

open Finset

private theorem outside (I : Finset R) (h : #I < 5) : ∃ r, r ∉ I := by
  have h' : 0 < #Iᶜ := by rw [card_compl, ZMod.card]; omega
  obtain ⟨r, hr⟩ := card_pos.mp h'
  exact ⟨r, mem_compl.mp hr⟩

private theorem active (B : R → Finset S) (hp : ∃ r, (B r).Nonempty)
    (hr : ∀ r, #(B r) ≤ 3) (hc : ∀ j, #(col B j) ≤ 2)
    (h3 : Bound B 3 7) (e : R) : ∃ j, e ∈ col B j := by
  by_contra h
  have he : B e = ∅ := eq_empty_iff_forall_notMem.mpr
    fun j hj => h ⟨j, mem_col.mpr hj⟩
  obtain ⟨r, j, hj⟩ := hp
  obtain ⟨s, hs⟩ := outside (insert e (col B j))
    ((card_insert_le _ _).trans_lt (by have := hc j; omega))
  rw [mem_insert, not_or] at hs
  have hne : B r ≠ B s := fun h' => hs.2 (mem_col.mpr (h' ▸ hj))
  have her : e ≠ r := fun h' => h ⟨j, mem_col.mpr (h' ▸ hj)⟩
  have ht := (empty_pair B h3 e he r s her (Ne.symm hs.1) hne).trans (card_union_le _ _)
  have := hr r
  have := hr s
  omega

private theorem separated (B : R → Finset S) (h3 : Bound B 3 7)
    {j k : S} {i : R} (hj : #(col B j) = 2) (hk : #(col B k) = 2)
    (hi : i ∈ col B k) (hn : i ∉ col B j) : Disjoint (col B j) (col B k) := by
  apply disjoint_left.mpr
  intro a ha hak
  have hp : 0 < #(col B k ∩ col B j) :=
    card_pos.mpr ⟨a, mem_inter.mpr ⟨hak, ha⟩⟩
  have hq : 0 < #(col B k \ col B j) :=
    card_pos.mpr ⟨i, mem_sdiff.mpr ⟨hi, hn⟩⟩
  have hs : Hits B (col B j)ᶜ := by
    refine ⟨k, ?_⟩
    have := card_sdiff_add_card_inter (col B k) (col B j)
    rw [← sdiff_eq_inter_compl]
    omega
  have hfull := h3 _ (by rw [card_compl, ZMod.card, hj]) hs
  have he : (col B j)ᶜ.biUnion B = univ := by
    apply (card_eq_iff_eq_univ _).mp
    exact le_antisymm (card_le_univ _) (by rw [ZMod.card]; exact hfull)
  obtain ⟨r, hr, hjr⟩ := mem_biUnion.mp (show j ∈ (col B j)ᶜ.biUnion B by rw [he]; exact mem_univ _)
  exact mem_compl.mp hr (mem_col.mpr hjr)

theorem six (B : R → Finset S) (hp : ∃ r, (B r).Nonempty)
    (hr : ∀ r, #(B r) ≤ 3) (hc : ∀ j, #(col B j) ≤ 2)
    (h3 : Bound B 3 7) (h5 : Bound B 5 8) : False := by
  have pair {r : R} {j : S} (hj : r ∈ col B j) : #(col B j) = 2 := by
    have hp' := card_pos.mpr (show (col B j).Nonempty from ⟨r, hj⟩)
    have hu := hc j
    by_contra hne
    have hhit : Hits B univ := ⟨j, by rw [inter_univ]; omega⟩
    have h := (h5 univ (by rw [card_univ, ZMod.card]) hhit).trans (card_le_univ _)
    rw [ZMod.card] at h
    omega
  obtain ⟨j, hj⟩ := active B hp hr hc h3 0
  obtain ⟨r, hrj⟩ := outside (col B j) (by rw [pair hj]; decide)
  obtain ⟨k, hk⟩ := active B hp hr hc h3 r
  have hjk := separated B h3 (pair hj) (pair hk) hk hrj
  obtain ⟨s, hs⟩ := outside (col B j ∪ col B k)
    (by rw [card_union_of_disjoint hjk, pair hj, pair hk]; decide)
  rw [mem_union, not_or] at hs
  obtain ⟨l, hl⟩ := active B hp hr hc h3 s
  have hjl := separated B h3 (pair hj) (pair hl) hl hs.1
  have hkl := separated B h3 (pair hk) (pair hl) hl hs.2
  have h := card_le_univ ((col B j ∪ col B k) ∪ col B l)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hjl, hkl⟩),
    card_union_of_disjoint hjk, pair hj, pair hk, pair hl, ZMod.card] at h
  omega

end A36.Cycle35
