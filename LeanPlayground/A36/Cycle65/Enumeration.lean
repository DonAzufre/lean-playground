module

public import LeanPlayground.A36.Cycle65.Cases
public import LeanPlayground.A36.Cycle65.Count

/-! # From column multiplicities to the four support configurations -/

@[expose] public section

namespace A36.Cycle65

open Finset Cycle55

private theorem from_profile (S : ZMod 13 → Finset (ZMod 5))
    (hsym : ∀ r j, -r ∈ S (-j) ↔ r ∈ S j) (H : Histogram)
    (he : ∀ (P : Finset (ZMod 5) → Prop) [DecidablePred P],
      #{j | P (S j)} = H.count P)
    (a b c : ℕ) (h : Profile H a b c) : Cases S a b c := by
  have empty (h : H.count (fun s => s = ∅) = 1) :
      ∀ j, S j = ∅ ↔ j = 0 := by
    have hf (j) : S (-j) = ∅ ↔ S j = ∅ := by
      simp only [eq_empty_iff_forall_notMem]
      constructor
      · intro ht r
        rw [← hsym r j]
        apply ht
      · intro ht r
        simpa using mt (hsym (-r) j).mp (ht (-r))
    rw [← he, card_eq_one] at h
    obtain ⟨i, hi⟩ := h
    have hi' (j) : S j = ∅ ↔ j = i := by
      simpa using (show j ∈ ({k | S k = ∅} : Finset _) ↔ j ∈ ({i} : Finset _) by rw [hi])
    have hi0 : i = 0 := by
      have hn := (hi' (-i)).mp ((hf i).mpr ((hi' i).mpr rfl))
      exact ((ZMod.neg_eq_self_iff i).mp hn).resolve_right (by omega)
    exact fun j => by rw [hi', hi0]
  have hm (r : ZMod 5) : H.count (fun s => r ∈ s) = m S r := (he _).symm
  have hall (P : Finset (ZMod 5) → Prop) [DecidablePred P]
      (hz : H.count (fun s => ¬P s) = 0) : ∀ j, P (S j) := by
    rw [← he] at hz
    intro j
    by_contra hn
    exact (card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hn⟩⟩).ne' hz
  simp only [Profile, hm] at h
  rcases h with ⟨ha, h1, h2, he, hp⟩ | ⟨hb, h1, h2, h0, hac⟩ | h | h
  · left
    refine ⟨ha, (empty he 0).mpr rfl, h1, h2, fun j hj => ?_⟩
    exact (hall _ hp j).resolve_left (mt (empty he j).mp hj)
  · right; left
    refine ⟨hb, h1, h2, h0, ?_⟩
    exact hac.imp_right (fun h => ⟨h.1, h.2.1, (empty h.2.2 0).mpr rfl⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · obtain ⟨ha, hb, hc, hp, hm⟩ := h
    right; right; right
    refine ⟨ha, hb, hc, ?_, hm⟩
    exact hp.imp (fun h => ⟨h.1, h.2.1, hall _ h.2.2⟩)
      (fun h => ⟨h.1, h.2.1, hall _ h.2.2⟩)

/-- The inequalities on row unions leave just the four cases needed
for the final frequency argument. -/
theorem support_cases (S : ZMod 13 → Finset (ZMod 5)) (a b c : ℕ)
    (hodd : a = 0 ∨ Odd a) (hsum : a + 2 * b + 2 * c ≤ 26)
    (hbc : c ≤ b) (hpos : 1 ≤ c) (hmax : max a b ≤ 13)
    (hS : ∃ j, (S j).Nonempty)
    (hsym : ∀ r j, -r ∈ S (-j) ↔ r ∈ S j)
    (hrow : ∀ r, #{j | r ∈ S j} ≤ 6)
    (hcol : ∀ j, #(S j) ≤ 2)
    (h1 : ∀ r, (∃ j, r ∈ S j) → 14 ≤ #{j | r ∈ S j} + max a b)
    (h2 : ∀ I : Finset (ZMod 5), #I = 2 → (∃ j, #(S j ∩ I) = 1) →
       14 ≤ #{j | ∃ r ∈ I, r ∈ S j} + b)
    (h3 : 8 ≤ b → ∀ I : Finset (ZMod 5), #I = 3 →
       (∃ j, #(S j ∩ I) = 1) → 14 ≤ #{j | ∃ r ∈ I, r ∈ S j} + max a c)
    (h3s : a = 3 → b = 9 → c = 2 → ∀ I : Finset (ZMod 5), #I = 3 →
       11 ≤ #{j | ∃ r ∈ I, r ∈ S j})
    (hzero : a = 0 → S 0 = ∅)
    (hnos : a = 0 → ∀ j, #(S j) ≠ 1)
    (hsum0 : a = 0 → ∀ t : ZMod 5,
       let m := #{j | ∃ r s, r ∈ S j ∧ s ∈ S j ∧ r ≠ s ∧ r + s ≠ t}
       m = 0 ∨ 14 ≤ m + c)
    (ha1 : a = 1 → ∀ j, (S j).Nonempty)
    (hc1 : c = 1 → ∀ j, S j = {0} ∨ (0 ∉ S j ∧ #(S j) = 2))
    (hc0 : c = 1 → max a b < 13 → ∀ j, 0 ∉ S j) :
    Cases S a b c := by
  obtain ⟨H, he, hp⟩ := histogram S hsym hcol
  have hex (P : Finset (ZMod 5) → Prop) [DecidablePred P] :
      0 < H.count P ↔ ∃ j, P (S j) := by
    rw [← he, card_pos]
    simp [Finset.Nonempty]
  have hno (P : Finset (ZMod 5) → Prop) [DecidablePred P] :
      H.count P = 0 ↔ ∀ j, ¬ P (S j) := by
    simpa using not_congr (hex P)
  refine from_profile S hsym H he a b c ?_
  refine count_cases H a b c hodd hsum hbc hpos hmax ?_ ((hex _).mpr hS) ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← he, filter_true, card_univ, ZMod.card]
  · intro r
    rw [← he]
    exact hrow r
  · intro r
    by_cases h : H.count (fun s => r ∈ s) = 0
    · exact Or.inl h
    · right
      rw [← he]
      exact h1 r ((hex _).mp (Nat.pos_of_ne_zero h))
  · intro I hI
    by_cases h : H.count (fun s => #(s ∩ I) = 1) = 0
    · exact Or.inl h
    · right
      rw [← he]
      exact h2 I hI ((hex _).mp (Nat.pos_of_ne_zero h))
  · intro hb I hI
    by_cases h : H.count (fun s => #(s ∩ I) = 1) = 0
    · exact Or.inl h
    · right
      rw [← he]
      exact h3 hb I hI ((hex _).mp (Nat.pos_of_ne_zero h))
  · intro ha hb hc I hI
    rw [← he]
    exact h3s ha hb hc I hI
  · intro ha
    exact ⟨(hex _).mpr ⟨0, hzero ha⟩, hp (hzero ha)⟩
  · intro ha
    exact (hno _).mpr (hnos ha)
  · intro ha t
    rw [← he]
    exact hsum0 ha t
  · intro ha
    exact (hno _).mpr (fun j => (ha1 ha j).ne_empty)
  · intro hc
    exact (hno _).mpr (fun j => not_not.mpr (hc1 hc j))
  · intro hc hm
    exact (hno _).mpr (hc0 hc hm)

end A36.Cycle65
