module

public import LeanPlayground.A36.Cycle35.Support
import Mathlib.Tactic.FinCases

/-! # Symmetric frequency budgets on five rows

Write the five slice sizes as `a, b, b, c, c` with `b ≥ c`. The row bounds
follow by excluding the largest relevant modes. A group of four rows
with a column occurring exactly once forces the smallest pair to be nonempty.
-/

@[expose] public section

namespace A36.Cycle35

open Finset

private theorem four_hits (B : R → Finset S) (hp : ∃ r, (B r).Nonempty)
    (hc : ∀ j, #(col B j) ≤ 2) : ∃ I : Finset R, #I = 4 ∧ Hits B I := by
  obtain ⟨r, j, hj⟩ := hp
  have hpos : 0 < #(col B j) := card_pos.mpr ⟨r, mem_col.mpr hj⟩
  have hle := hc j
  obtain ⟨s, hs⟩ : ∃ s, #((col B j).erase s) = 1 := by
    by_cases he : #(col B j) = 2
    · exact ⟨r, by rw [card_erase_of_mem (mem_col.mpr hj), he]⟩
    · have hlt : #(col B j) < #(univ : Finset R) := by rw [card_univ, ZMod.card]; omega
      obtain ⟨s, _, h⟩ := exists_mem_notMem_of_card_lt_card hlt
      exact ⟨s, by rw [erase_eq_of_notMem h]; omega⟩
  refine ⟨univ.erase s, by rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card], j, ?_⟩
  rw [inter_erase, inter_univ, hs]

/-- The four support bounds used in the combinatorial case split. -/
theorem frequency (B : R → Finset S) (A : R → ℕ)
    (hp : ∃ r, (B r).Nonempty) (hc : ∀ j, #(col B j) ≤ 2)
    (hsym : ∀ l, A (-l) = A l)
    (hr : ∀ (I J : Finset R), #I = #J + 1 → Hits B I →
      ∀ m : ℕ, (∀ l ∉ J, A l ≤ m) → 8 ≤ #(I.biUnion B) + m) :
    ∃ a b c : ℕ, (∑ l, A l) = a + 2 * b + 2 * c ∧ 1 ≤ c ∧ c ≤ b ∧
      Bound B 1 (8 - max a b) ∧ Bound B 2 (8 - b) ∧
      Bound B 3 (8 - max a c) ∧ Bound B 5 (8 - a) := by
  let a := A 0
  let b := max (A 1) (A 2)
  let c := min (A 1) (A 2)
  have casesR : ∀ l : R, l = 0 ∨ l = 1 ∨ l = -1 ∨ l = 2 ∨ l = -2 := by decide
  have hlarge (l : R) (hl : l ≠ 0) : A l ≤ b := by
    rcases casesR l with rfl | rfl | rfl | rfl | rfl
    · exact (hl rfl).elim
    · exact le_max_left _ _
    · rw [hsym]; exact le_max_left _ _
    · exact le_max_right _ _
    · rw [hsym]; exact le_max_right _ _
  obtain ⟨J, hJ, h0, hsmall⟩ : ∃ J : Finset R, #J = 2 ∧ 0 ∉ J ∧
      ∀ l : R, l ≠ 0 → l ∉ J → A l ≤ c := by
    rcases le_total (A 1) (A 2) with h|h
    · refine ⟨{2, -2}, by decide, by decide, fun l hl he => ?_⟩
      rw [show c = A 1 from min_eq_left h]
      rcases casesR l with rfl | rfl | rfl | rfl | rfl
      · exact (hl rfl).elim
      · exact le_rfl
      · exact (hsym 1).le
      · exact (he (by decide)).elim
      · exact (he (by decide)).elim
    · refine ⟨{1, -1}, by decide, by decide, fun l hl he => ?_⟩
      rw [show c = A 2 from min_eq_right h]
      rcases casesR l with rfl | rfl | rfl | rfl | rfl
      · exact (hl rfl).elim
      · exact (he (by decide)).elim
      · exact (he (by decide)).elim
      · exact le_rfl
      · exact (hsym 2).le
  refine ⟨a, b, c, ?_, ?_, min_le_max, ?_, ?_, ?_, ?_⟩
  · rw [show (univ : Finset R) = {0, 1, -1, 2, -2} by decide,
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_singleton, hsym, hsym]
    dsimp [a, b, c]
    omega
  · obtain ⟨I, hi, hh⟩ := four_hits B hp hc
    have h := hr I (insert 0 J) (by rw [hi, card_insert_of_notMem h0, hJ]) hh c
      (fun l hl => hsmall l (fun e => hl (mem_insert.mpr (Or.inl e)))
        (fun h => hl (mem_insert.mpr (Or.inr h))))
    have hle := card_le_univ (I.biUnion B)
    rw [ZMod.card] at hle
    omega
  · intro I hi hh
    apply Nat.sub_le_iff_le_add.mpr
    apply hr I ∅ (by rw [hi, card_empty]) hh
    intro l _
    by_cases hl : l = 0
    · exact hl ▸ le_max_left _ _
    · exact (hlarge l hl).trans (le_max_right _ _)
  · intro I hi hh
    exact Nat.sub_le_iff_le_add.mpr
      (hr I {0} (by rw [hi, card_singleton]) hh b (fun l h => hlarge l (by simpa using h)))
  · intro I hi hh
    apply Nat.sub_le_iff_le_add.mpr
    apply hr I J (by rw [hi, hJ]) hh
    intro l hl
    by_cases he : l = 0
    · exact he ▸ le_max_left _ _
    · exact (hsmall l he hl).trans (le_max_right _ _)
  · intro I hi hh
    apply Nat.sub_le_iff_le_add.mpr
    apply hr I (univ.erase 0) (by rw [hi, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]) hh
    intro l hl
    have h : l = 0 := by simpa using hl
    exact h ▸ le_rfl

end A36.Cycle35
