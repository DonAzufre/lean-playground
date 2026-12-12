module

public import LeanPlayground.A36.Cycle55.Count

/-!
# From column supports to their multiplicities

Every constraint after the row estimates counts columns with some
property of their support. Reflection groups the sixteen possible
supports into ten classes. If the central column vanishes, the two
nonempty reflection-invariant pairs each occur an even number of times.
-/

@[expose] public section

namespace A36.Cycle55

open Finset

/-- The support conditions forced by the five widths and the row
estimates are inconsistent on the eleven columns. -/
theorem support_impossible (S : ZMod 11 → Finset (ZMod 5)) (a b c : ℕ)
    (hodd : a = 0 ∨ Odd a) (hsum : a + 2 * b + 2 * c ≤ 22)
    (hbc : c ≤ b) (hpos : 1 ≤ c) (hmax : max a b ≤ 11)
    (hS : ∃ j, (S j).Nonempty)
    (hsym : ∀ r j, -r ∈ S (-j) ↔ r ∈ S j)
    (hrow : ∀ r, #{j | r ∈ S j} ≤ 5)
    (hcol : ∀ j, #(S j) ≤ 2)
    (h1 : ∀ r, (∃ j, r ∈ S j) → 12 ≤ #{j | r ∈ S j} + max a b)
    (h2 : ∀ I : Finset (ZMod 5), #I = 2 → (∃ j, #(S j ∩ I) = 1) →
       12 ≤ #{j | ∃ r ∈ I, r ∈ S j} + b)
    (h3 : a = 1 → 7 ≤ b → ∀ I : Finset (ZMod 5), #I = 3 →
       (∃ j, #(S j ∩ I) = 1) → 12 ≤ #{j | ∃ r ∈ I, r ∈ S j} + c)
    (h3s : a = 3 → b = 7 → c = 2 → ∀ I : Finset (ZMod 5), #I = 3 →
       9 ≤ #{j | ∃ r ∈ I, r ∈ S j})
    (hzero : a = 0 → S 0 = ∅)
    (hnos : a = 0 → ∀ j, #(S j) ≠ 1)
    (hsum0 : a = 0 → ∀ t : ZMod 5,
       let m := #{j | ∃ r s, r ∈ S j ∧ s ∈ S j ∧ r ≠ s ∧ r + s ≠ t}
       m = 0 ∨ 12 ≤ m + c)
    (ha1 : a = 1 → ∀ j, (S j).Nonempty)
    (hc1 : c = 1 → ∀ j, S j = {0} ∨ (0 ∉ S j ∧ #(S j) = 2))
    (hc0 : c = 1 → max a b < 11 → ∀ j, 0 ∉ S j) :
    False := by
  obtain ⟨H, he, hp⟩ := histogram S hsym hcol
  have hex (P : Finset (ZMod 5) → Prop) [DecidablePred P] :
      0 < H.count P ↔ ∃ j, P (S j) := by
    rw [← he, card_pos]
    simp [Finset.Nonempty]
  have hno (P : Finset (ZMod 5) → Prop) [DecidablePred P] :
      H.count P = 0 ↔ ∀ j, ¬ P (S j) := by
    simpa using not_congr (hex P)
  refine count_impossible H a b c hodd hsum hbc hpos hmax ?_ ((hex _).mpr hS) ?_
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
  · intro ha hb I hI
    by_cases h : H.count (fun s => #(s ∩ I) = 1) = 0
    · exact Or.inl h
    · right
      rw [← he]
      exact h3 ha hb I hI ((hex _).mp (Nat.pos_of_ne_zero h))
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

end A36.Cycle55
