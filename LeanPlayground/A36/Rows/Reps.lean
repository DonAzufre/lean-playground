module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators

/-!
# Reflection pairs in odd cyclic groups

Keep the element with smaller natural representative from each pair
`{i, -i}`. The union of the pairs selected by a list records which rows
are forced to vanish after observing only the listed representatives.
-/

@[expose] public section

namespace A36.Rows

open Finset

/-- Representatives of two-element reflection orbits. -/
abbrev Reps (p : ℕ) [NeZero p] := {i : ZMod p // i.val < (-i).val}

variable {p : ℕ} [NeZero p]

theorem repr_ne_zero (i : Reps p) : i.val ≠ 0 := by
  intro h
  simpa [h] using i.property

theorem exists_repr (ho : Odd p) (x : ZMod p) (hx : x ≠ 0) :
    ∃ i : Reps p, x = i.val ∨ x = -i.val := by
  rcases lt_trichotomy x.val (-x).val with h | h | h
  · exact ⟨⟨x, h⟩, Or.inl rfl⟩
  · have he := ((ZMod.neg_eq_self_iff x).mp (ZMod.val_injective p h.symm)).resolve_left hx
    have := Nat.odd_iff.mp ho
    omega
  · exact ⟨⟨-x, by simpa using h⟩, Or.inr (neg_neg x).symm⟩

def pairs (R : Finset (Reps p)) : Finset (ZMod p) :=
  R.image Subtype.val ∪ R.image fun i => -i.val

private theorem mem_pairs {R : Finset (Reps p)} {x : ZMod p} :
    x ∈ pairs R ↔ ∃ i ∈ R, x = i.val ∨ x = -i.val := by
  rw [pairs, mem_union, mem_image, mem_image]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, hi, Or.inl rfl⟩
    · exact ⟨i, hi, Or.inr rfl⟩
  · rintro ⟨i, hi, rfl | rfl⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩

private theorem zero_not_mem_pairs (R : Finset (Reps p)) : 0 ∉ pairs R := by
  intro h
  obtain ⟨i, _, hi⟩ := mem_pairs.mp h
  exact repr_ne_zero i (by simpa [eq_comm] using hi)

private theorem pairs_univ (ho : Odd p) :
    insert 0 (pairs (univ : Finset (Reps p))) = univ := by
  refine eq_univ_of_forall fun x => mem_insert.mpr ?_
  by_cases hx : x = 0
  · exact Or.inl hx
  · obtain ⟨i, hi⟩ := exists_repr ho x hx
    exact Or.inr (mem_pairs.mpr ⟨i, mem_univ _, hi⟩)

private theorem sum_pairs (R : Finset (Reps p)) (f : ZMod p → ℕ)
    (he : ∀ i, f (-i) = f i) :
    ∑ i ∈ pairs R, f i = 2 * ∑ i ∈ R, f i.val := by
  have hd : Disjoint (R.image Subtype.val) (R.image fun i => -i.val) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, hj⟩ := mem_image.mp hx'
    have h := i.property
    rw [← hj, neg_neg] at h
    exact h.not_ge j.property.le
  have hinj : Function.Injective (fun i : Reps p => -i.val) :=
    neg_injective.comp Subtype.val_injective
  rw [pairs, sum_union hd, sum_image (Subtype.val_injective.injOn),
    sum_image hinj.injOn, two_mul]
  simp only [he]

/-- An even function can be summed using the center and the representatives. -/
theorem sum_reps (ho : Odd p) (f : ZMod p → ℕ) (he : ∀ i, f (-i) = f i) :
    f 0 + 2 * ∑ i : Reps p, f i.val = ∑ i, f i := by
  rw [← pairs_univ ho, sum_insert (zero_not_mem_pairs _), sum_pairs _ _ he]

theorem card_reps (ho : Odd p) : 2 * Fintype.card (Reps p) + 1 = p := by
  simpa [ZMod.card, add_comm] using sum_reps ho (fun _ => 1) (fun _ => rfl)

/-- Rows covered by the listed representatives and their negatives. -/
def spread (I : List (Reps p)) : Finset (ZMod p) := pairs I.toFinset

theorem mem_spread {x : ZMod p} {I : List (Reps p)} :
    x ∈ spread I ↔ ∃ i ∈ I, x = i.val ∨ x = -i.val := by
  simp only [spread, mem_pairs, List.mem_toFinset]

theorem zero_not_mem_spread (I : List (Reps p)) : 0 ∉ spread I :=
  zero_not_mem_pairs _

theorem card_spread {I : List (Reps p)} (hi : I.Nodup) : #(spread I) = 2 * I.length := by
  simpa [spread, List.toFinset_card_of_nodup hi] using
    sum_pairs I.toFinset (fun _ => 1) (fun _ => rfl)

theorem spread_univ (ho : Odd p) {I : List (Reps p)} (hI : ∀ i, i ∈ I) :
    insert 0 (spread I) = univ := by
  have he : I.toFinset = univ := eq_univ_of_forall fun i => List.mem_toFinset.mpr (hI i)
  rw [spread, he, pairs_univ ho]

end A36.Rows
