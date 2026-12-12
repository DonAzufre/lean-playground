import Std

/-!
# The finite part of the growth-rate argument for the 21-cycle

The labels distinguish the two extreme growth rates from *all* intermediate
ones. In particular equal labels do not imply equal intermediate rates.
-/

namespace A36.Cycle21

inductive Mark where
  | low | mid | high
  deriving DecidableEq, Repr

open Mark

/-- The other ten entries are determined by reflection. -/
abbrev Labels := Fin 11 → Mark

/-- Reduce modulo 21 and identify opposite indices. -/
def fold (j : Nat) : Fin 11 :=
  ⟨min (j % 21) (21 - j % 21), by omega⟩

/-- All indices in the residue class of `r` modulo `d`, including multiplicities
when two indices are identified by reflection. -/
def group (d r : Nat) : List (Fin 11) :=
  (List.range (21 / d)).map fun i => fold (r + d * i)

/-- Number of terms of maximal growth in the correlation at shift `r`. -/
def jumps (s : Labels) (r : Nat) : Nat :=
  (List.range 21).countP fun j => decide (s (fold j) = low ∧ s (fold (j + r)) = high)

/-- Twice the numerator of an endpoint with denominator 21. If the group
contains an intermediate entry, move the endpoint inwards by one grid unit.
For the upper endpoint use `42 - bound s d r low`. -/
def bound (s : Labels) (d r : Nat) (m : Mark) : Nat :=
  2 * d * ((group d r).countP fun i => decide (s i = m)) +
  if ∃ i ∈ group d r, s i = mid then 1 else 0

/-- The two necessary tests. The endpoints before inward adjustment lie
on the even points of the grid, so adjacent distinct endpoints always leave
room for an odd point. -/
def survives (s : Labels) : Prop :=
  (∃ i, s i = low) ∧ (∃ i, s i = high) ∧
  (∀ r ∈ List.range 10, jumps s (r + 1) ≠ 1) ∧
  ∃ k ∈ List.range 43, ∀ d ∈ [3, 7], ∀ r ∈ List.range d,
    bound s d r high ≤ k ∧ bound s d r low ≤ 42 - k

def representative : Labels := fun i =>
  [low, low, mid, high, low, high, high, high, high, mid, high][i.val]'i.isLt

def reindex (u : Nat) (s : Labels) : Labels := fun i => s (fold (u * i.val))

def invert (s : Labels) : Labels := fun i =>
  match s i with
  | low => high
  | mid => mid
  | high => low

/-- Representatives of the units modulo 21 up to sign. -/
def multipliers : List Nat := [1, 2, 4, 5, 8, 10]

def inOrbit (s : Labels) : Prop :=
  ∃ u ∈ multipliers, s = reindex u representative ∨ s = invert (reindex u representative)

end A36.Cycle21
