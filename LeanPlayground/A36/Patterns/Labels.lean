module

public import Std

/-!
# The finite part of the growth-rate argument for cycles

The labels distinguish the two extreme growth rates from *all* intermediate
ones. In particular equal labels do not imply equal intermediate rates.
-/

@[expose] public section

namespace A36.Patterns

inductive Mark where
  | low | mid | high
  deriving DecidableEq, Repr

open Mark

/-- Keep one representative of each pair of opposite indices. -/
abbrev Labels (n : Nat) := Fin (n / 2 + 1) → Mark

variable {n : Nat}

/-- Reduce modulo n and identify opposite indices. -/
def fold (n j : Nat) : Fin (n / 2 + 1) :=
  ⟨min (j % n) (n - j % n), by omega⟩

/-- All indices in the residue class of `r` modulo `d`, including multiplicities
when two indices are identified by reflection. -/
def group (n d r : Nat) : List (Fin (n / 2 + 1)) :=
  (List.range (n / d)).map fun i => fold n (r + d * i)

/-- Number of terms of maximal growth in the correlation at shift `r`. -/
def jumps (s : Labels n) (r : Nat) : Nat :=
  (List.range n).countP fun j => decide (s (fold n j) = low ∧ s (fold n (j + r)) = high)

/-- Twice the numerator of an endpoint with denominator n. If the group
contains an intermediate entry, move the endpoint inwards by one grid unit.
For the upper endpoint use `2 * n - bound s d r low`. -/
def bound (s : Labels n) (d r : Nat) (m : Mark) : Nat :=
  2 * d * ((group n d r).countP fun i => decide (s i = m)) +
  if ∃ i ∈ group n d r, s i = mid then 1 else 0

/-- The two necessary tests. The endpoints before inward adjustment lie
on the even points of the grid, so adjacent distinct endpoints always leave
room for an odd point. -/
def survives (D : List Nat) (s : Labels n) : Prop :=
  (∃ i, s i = low) ∧ (∃ i, s i = high) ∧
  (∀ r ∈ List.range (n / 2), jumps s (r + 1) ≠ 1) ∧
  ∃ k ∈ List.range (2 * n + 1), ∀ d ∈ D, ∀ r ∈ List.range d,
    bound s d r high ≤ k ∧ bound s d r low ≤ 2 * n - k

end A36.Patterns
