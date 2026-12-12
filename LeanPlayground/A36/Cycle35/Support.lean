module

public import LeanPlayground.A36.Weight
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Union

/-! # Incidence bounds for a five-by-seven support pattern -/

@[expose] public section

namespace A36.Cycle35

open Finset

abbrev R := ZMod 5
abbrev S := ZMod 7

/-- Rows incident to a given column. -/
def col (B : R → Finset S) (j : S) : Finset R := univ.filter fun i => j ∈ B i

@[simp] theorem mem_col {B : R → Finset S} {j : S} {i : R} :
    i ∈ col B j ↔ j ∈ B i := by simp [col]

/-- Among the chosen rows, one column occurs exactly once. -/
def Hits (B : R → Finset S) (I : Finset R) : Prop :=
  ∃ j, #((col B j) ∩ I) = 1

/-- Any such choice of `k` rows covers at least `m` columns. -/
def Bound (B : R → Finset S) (k m : ℕ) : Prop :=
  ∀ I : Finset R, #I = k → Hits B I → m ≤ #(I.biUnion B)

theorem total_eq (B : R → Finset S) :
    ∑ r, #(B r) = ∑ j, #(col B j) := by
  simp only [col, card_filter]
  rw [sum_comm]
  simp

theorem total_le (B : R → Finset S) (hc : ∀ j, #(col B j) ≤ 2) :
    ∑ r, #(B r) ≤ 14 := by
  rw [total_eq]
  simpa [ZMod.card] using sum_le_sum (s := univ) (fun j _ => hc j)

theorem small_row (B : R → Finset S) (hc : ∀ j, #(col B j) ≤ 2) :
    ∃ r, #(B r) ≤ 2 := by
  by_contra! h
  have h' : 15 ≤ ∑ r, #(B r) := by
    simpa [ZMod.card] using sum_le_sum (s := univ) (fun r _ => show 3 ≤ #(B r) from h r)
  exact (by decide : ¬ 15 ≤ 14) (h'.trans (total_le B hc))

theorem pair_hits (B : R → Finset S) (r s : R) (hne : B r ≠ B s) : Hits B {r, s} := by
  by_contra h
  apply hne
  ext j
  constructor
  · intro hr
    by_contra hs
    apply h
    refine ⟨j, card_eq_one.mpr ⟨r, ?_⟩⟩
    ext i
    simp
    grind
  · intro hs
    by_contra hr
    apply h
    refine ⟨j, card_eq_one.mpr ⟨s, ?_⟩⟩
    ext i
    simp
    grind

theorem pair_union (B : R → Finset S) {m : ℕ} (h : Bound B 2 m)
    (r s : R) (hne : B r ≠ B s) : m ≤ #(B r ∪ B s) := by
  have hrs : r ≠ s := fun e => hne (congrArg B e)
  simpa using h _ (card_pair hrs) (pair_hits B r s hne)

theorem empty_pair (B : R → Finset S) {m : ℕ} (h : Bound B 3 m)
    (e : R) (he : B e = ∅) (r s : R) (her : e ≠ r) (hes : e ≠ s)
    (hne : B r ≠ B s) : m ≤ #(B r ∪ B s) := by
  have hrs : r ≠ s := fun a => hne (congrArg B a)
  have hc : #({e, r, s} : Finset R) = 3 := by
    rw [card_insert_of_notMem (by simp [her, hes]), card_pair hrs]
  have hh : Hits B {e, r, s} := by
    obtain ⟨j, hj⟩ := pair_hits B r s hne
    have hij : col B j ∩ {e, r, s} = col B j ∩ {r, s} := by
      ext i
      simp
      grind
    exact ⟨j, hij.symm ▸ hj⟩
  simpa [he] using h _ hc hh

end A36.Cycle35
