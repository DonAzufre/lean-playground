module

public import LeanPlayground.A36.Cycle35.Support

/-!
# The case of two frequency slices of size five

Every nonempty row has three entries, so at least one row is empty.
The three-row bound makes this the unique empty row and forces unequal
nonempty supports to be disjoint. A saturated original array would then
partition seven columns into triples.
-/

@[expose] public section

namespace A36.Cycle35

open Finset

theorem full_rows (B : R → Finset S) (h1 : Bound B 1 3) (r : R) (hr : (B r).Nonempty) :
    3 ≤ #(B r) := by
  obtain ⟨j, hj⟩ := hr
  have hh : Hits B {r} := ⟨j, by simp [hj]⟩
  simpa using h1 _ (card_singleton r) hh

private theorem all_columns (F : R → Finset S) (hc : ∀ j, #(col F j) ≤ 2)
    (ht : ∑ r, #(F r) = 14) (j : S) : #(col F j) = 2 := by
  rw [total_eq] at ht
  by_contra h
  have hlt := sum_lt_sum (s := univ) (fun k _ => hc k)
    ⟨j, mem_univ _, lt_of_le_of_ne (hc j) h⟩
  simp [ZMod.card, ht] at hlt

theorem five (F B : R → Finset S) (hp : ∃ r, (B r).Nonempty)
    (hs : ∀ r, B r ⊆ F r) (hr : ∀ r, #(F r) ≤ 3)
    (hc : ∀ j, #(col F j) ≤ 2) (hc' : ∀ j, #(col B j) ≤ 2)
    (h1 : Bound B 1 3) {m : ℕ} (h3 : Bound B 3 m) (hm : 6 ≤ m)
    (ht : 7 ≤ m ∨ ∑ r, #(F r) = 14) : False := by
  obtain ⟨e, he⟩ := small_row B hc'
  have he' : B e = ∅ := by
    by_contra h
    exact (by decide : ¬ 3 ≤ 2) ((full_rows B h1 e (nonempty_iff_ne_empty.mpr h)).trans he)
  have hb (r) : #(B r) ≤ 3 := (card_le_card (hs r)).trans (hr r)
  have hp' (r) (her : e ≠ r) : (B r).Nonempty := by
    by_contra hem
    have hr' := not_nonempty_iff_eq_empty.mp hem
    obtain ⟨i, hi⟩ := hp
    have hei : e ≠ i := fun h => hi.ne_empty (h ▸ he')
    have hne : B r ≠ B i := fun h => hi.ne_empty (h.symm.trans hr')
    have h := empty_pair B h3 e he' r i her hei hne
    rw [hr', empty_union] at h
    have := hb i
    omega
  have hsat (r) (her : e ≠ r) : B r = F r :=
    eq_of_subset_of_card_le (hs r) ((hr r).trans (full_rows B h1 r (hp' r her)))
  let J := (univ : Finset R).erase e
  have ht' : ∑ r, #(F r) = 14 := by
    rcases ht with h7 | h14
    · obtain ⟨i, hi⟩ := hp
      have hei : e ≠ i := fun h => hi.ne_empty (h ▸ he')
      obtain ⟨j, hj⟩ := hi
      have hj' : J ⊆ col B j := by
        intro r hrj
        have her := (mem_erase.mp hrj).1.symm
        rw [mem_col]
        by_cases h : B r = B i
        · rwa [h]
        have hle := (empty_pair B h3 e he' r i her hei h).trans (card_union_le _ _)
        have := hb r
        have := hb i
        omega
      have hle := (card_le_card hj').trans (hc' j)
      simp [J, ZMod.card] at hle
    · exact h14
  have hcover : (J.image B).biUnion id = univ := by
    refine eq_univ_of_forall fun j => ?_
    obtain ⟨r, hrj, hre⟩ := exists_mem_ne (show 1 < #(col F j) by
      rw [all_columns F hc ht']; decide) e
    refine mem_biUnion.mpr ⟨B r, mem_image_of_mem B (mem_erase.mpr ⟨hre, mem_univ _⟩), ?_⟩
    simpa [hsat r hre.symm] using hrj
  have hdis : (↑(J.image B) : Set (Finset S)).PairwiseDisjoint id := by
    intro U hU V hV hne
    obtain ⟨r, hrJ, rfl⟩ := mem_image.mp hU
    obtain ⟨s, hsJ, rfl⟩ := mem_image.mp hV
    have hle := empty_pair B h3 e he' r s (mem_erase.mp hrJ).1.symm (mem_erase.mp hsJ).1.symm hne
    have hsum := card_union_add_card_inter (B r) (B s)
    have := hb r
    have := hb s
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by dsimp; omega))
  have hpartition := card_biUnion hdis
  have heach : ∀ U ∈ J.image B, #(id U) = 3 := by
    intro U hU
    obtain ⟨r, hrJ, rfl⟩ := mem_image.mp hU
    exact le_antisymm (hb r) (full_rows B h1 r (hp' r (mem_erase.mp hrJ).1.symm))
  rw [hcover, card_univ, ZMod.card, sum_eq_card_nsmul heach, smul_eq_mul] at hpartition
  omega

end A36.Cycle35
