module

public import LeanPlayground.A36.Cycle35.Support

/-! # Excluding the dominant zero frequency on the 5 × 7 grid

When the other frequency slices each have weight at most three, any two
unequal row supports cover at least five columns. A row of size at most
two leaves three other rows inside its five-column complement.
-/

@[expose] public section

namespace A36.Cycle35

open Finset

/-- Three sets of size three in five columns cannot have empty triple
intersection if each unequal pair covers all five columns. -/
private theorem three_rows (D A B C : Finset S) (hd : #D = 5)
    (ha : A ⊆ D) (hb : B ⊆ D) (hc : C ⊆ D)
    (na : #A = 3) (nb : #B = 3) (nc : #C = 3)
    (ab : A ≠ B → 5 ≤ #(A ∪ B)) (ac : A ≠ C → 5 ≤ #(A ∪ C))
    (bc : B ≠ C → 5 ≤ #(B ∪ C))
    (ht : ∀ j ∈ A, j ∈ B → j ∉ C) : False := by
  have ne {X Y Z : Finset S} (hx : X ⊆ D) (hz : Z ⊆ D) (nx : #X = 3) (nz : #Z = 3)
      (h : ∀ j ∈ X, j ∈ Y → j ∉ Z) : X ≠ Y := by
    intro he
    subst Y
    have hdis : Disjoint X Z := disjoint_left.mpr fun j hj => h j hj hj
    have hle := card_le_card (union_subset hx hz)
    rw [card_union_of_disjoint hdis, nx, nz, hd] at hle
    omega
  have dab := ab (ne ha hc na nc ht)
  have dac := ac (ne ha hb na nb (fun j h₁ h₂ h₃ => ht j h₁ h₃ h₂))
  have dbc := bc (ne hb ha nb na (fun j h₁ h₂ h₃ => ht j h₃ h₁ h₂))
  have hu : A ∪ B = D := eq_of_subset_of_card_le (union_subset ha hb) (by omega)
  have hle : #C ≤ #(A ∩ C) + #(B ∩ C) := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro j hj
    have h := hc hj
    rw [← hu, mem_union] at h
    exact mem_union.mpr (h.imp (fun x => mem_inter.mpr ⟨x, hj⟩) (fun x => mem_inter.mpr ⟨x, hj⟩))
  have := card_union_add_card_inter A C
  have := card_union_add_card_inter B C
  omega

/-- Pairwise coverage already contradicts the two sparsity bounds. -/
theorem dominant (B : R → Finset S) (hp : ∃ r, (B r).Nonempty)
    (hr : ∀ r, #(B r) ≤ 3) (hc : ∀ j, #(col B j) ≤ 2)
    (h2 : Bound B 2 5) : False := by
  obtain ⟨i, hi⟩ := small_row B hc
  have hi' : (B i).Nonempty := by
    obtain ⟨r, h⟩ := hp
    by_contra hne
    have h' := pair_union B h2 i r (fun e => hne (e.symm ▸ h))
    rw [not_nonempty_iff_eq_empty.mp hne, empty_union] at h'
    have := hr r
    omega
  obtain ⟨j, hj⟩ := hi'
  have hcount : 2 < #(col B j)ᶜ := by
    rw [card_compl, ZMod.card]
    have := hc j
    omega
  obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := two_lt_card_iff.mp hcount
  have row (r : R) (h : r ∈ (col B j)ᶜ) : #(B i) = 2 ∧ B r ⊆ (B i)ᶜ ∧ #(B r) = 3 := by
    have hne : B i ≠ B r := fun e =>
      mem_compl.mp h (mem_col.mpr (e ▸ hj))
    have := pair_union B h2 i r hne
    have := card_union_add_card_inter (B i) (B r)
    have := hr r
    refine ⟨by omega, ?_, by omega⟩
    have hdis : Disjoint (B i) (B r) := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    exact fun k hk => mem_compl.mpr fun hki => disjoint_left.mp hdis hki hk
  obtain ⟨ni, sa, na⟩ := row a ha
  obtain ⟨_, sb, nb⟩ := row b hb
  obtain ⟨_, sc, nc⟩ := row c hc'
  apply three_rows (B i)ᶜ (B a) (B b) (B c) (by rw [card_compl, ZMod.card, ni])
    sa sb sc na nb nc (pair_union B h2 a b) (pair_union B h2 a c) (pair_union B h2 b c)
  intro k hka hkb hkc
  have hk : 2 < #(col B k) := two_lt_card_iff.mpr
    ⟨a, b, c, mem_col.mpr hka, mem_col.mpr hkb,
      mem_col.mpr hkc, hab, hac, hbc⟩
  exact hk.not_ge (hc k)

end A36.Cycle35
