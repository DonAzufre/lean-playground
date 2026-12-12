module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card

/-! # Four possible support configurations in the five-by-thirteen grid -/

@[expose] public section

namespace A36.Cycle65

open Finset

/-- The number of occupied columns in row `r`. -/
def m (S : ZMod 13 → Finset (ZMod 5)) (r : ZMod 5) : ℕ :=
  #{j | r ∈ S j}

/-- The mode widths and row sizes left by the incidence inequalities. -/
def Cases (S : ZMod 13 → Finset (ZMod 5)) (a b c : ℕ) : Prop :=
  (a = 0 ∧ S 0 = ∅ ∧ m S 1 = 6 ∧ m S 2 = 6 ∧
    ∀ j ≠ 0, S j = {1, -1} ∨ S j = {2, -2}) ∨
  (b = 8 ∧ m S 1 = 6 ∧ m S 2 = 6 ∧ m S 0 = 0 ∧
    (min a c ≤ 2 ∨ (a = 3 ∧ c = 3 ∧ S 0 = ∅))) ∨
  (max a b = 9 ∧ m S 1 = 5 ∧ m S 2 = 5 ∧ c ≤ 3 ∧ a ≠ b) ∨
  (a = 11 ∧ b = 5 ∧ c = 2 ∧
    ((m S 1 ≤ 4 ∧ 2 ≤ m S 1 ∧ ∀ j, 1 ∈ S j ↔ -1 ∈ S j) ∨
     (m S 2 ≤ 4 ∧ 2 ≤ m S 2 ∧ ∀ j, 2 ∈ S j ↔ -2 ∈ S j)) ∧
    m S 0 + m S 1 + m S 2 > 13)

end A36.Cycle65
