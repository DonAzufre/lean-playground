module

public import LeanPlayground.A36.Cycle21.Enumeration
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs

/-!
# Elimination on the last orbit

In the residue field, terms of smaller valuation have already vanished.
The two remaining equations use only shifts one and four. This works in
every characteristic, with no estimates on the rates of convergence.
-/

@[expose] public section

namespace A36.Cycle21

open Patterns Patterns.Mark

variable {K : Type*} [Field K]

private def label (s : Labels 21) (i : ZMod 21) : Mark := s (fold 21 i.val)

private theorem eliminate_rep (f g : ZMod 21 → K)
    (sf : ∀ i, f (-i) = f i) (sg : ∀ i, g (-i) = g i)
    (hf : ∀ i, f i ≠ 0 ↔ label representative i = high)
    (hg : ∀ i, g i ≠ 0 ↔ label representative i = low)
    (hc : ∀ r, ∑ j, f (j + r) * g j = 0) : False := by
  have restrictSum (r : ZMod 21) (S : Finset (ZMod 21))
      (h : ∀ j, label representative (j + r) = high →
        label representative j = low → j ∈ S) : ∑ j ∈ S, f (j + r) * g j = 0 := by
    refine (Fintype.sum_subset ?_).trans (hc r)
    intro j hj
    exact h j ((hf _).mp (left_ne_zero_of_mul hj)) ((hg _).mp (right_ne_zero_of_mul hj))
  have h1 := restrictSum 1 {4, 17} (by decide +kernel)
  have h4 := restrictSum 4 {1, 4, 20} (by decide +kernel)
  have a : f 5 * g 4 + f 3 * g 4 = 0 := by
    rw [Finset.sum_insert (by decide), Finset.sum_singleton,
      show (4 + 1 : ZMod 21) = 5 by decide, show (17 + 1 : ZMod 21) = -3 by decide,
      show (17 : ZMod 21) = -4 by decide, sf, sg] at h1
    exact h1
  have b : f 5 * g 1 + (f 8 * g 4 + f 3 * g 1) = 0 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      show (1 + 4 : ZMod 21) = 5 by decide, show (4 + 4 : ZMod 21) = 8 by decide,
      show (20 + 4 : ZMod 21) = 3 by decide, show (20 : ZMod 21) = -1 by decide, sg] at h4
    exact h4
  have hg4 := (hg 4).mpr (by decide +kernel)
  rw [← add_mul] at a
  have hz := (mul_eq_zero.mp a).resolve_right hg4
  rw [add_left_comm, ← add_mul, hz, zero_mul, add_zero] at b
  exact mul_ne_zero ((hf 8).mpr (by decide +kernel)) hg4 b

private theorem eliminate_reindexed (u : ℕ) (hu : u ∈ multipliers)
    (f g : ZMod 21 → K) (sf : ∀ i, f (-i) = f i) (sg : ∀ i, g (-i) = g i)
    (hf : ∀ i, f i ≠ 0 ↔ label (reindex u representative) i = high)
    (hg : ∀ i, g i ≠ 0 ↔ label (reindex u representative) i = low)
    (hc : ∀ r, ∑ j, f (j + r) * g j = 0) : False := by
  have back : ∀ a ∈ multipliers, ∃ v : ZMod 21, a * v = 1 ∧
      ∀ i, label (reindex a representative) (v * i) = label representative i := by
    decide +kernel
  obtain ⟨v, hv, h⟩ := back u hu
  let w : (ZMod 21)ˣ := ⟨v, u, (mul_comm _ _).trans hv, hv⟩
  apply eliminate_rep (fun i => f (v * i)) (fun i => g (v * i))
  · simp only [mul_neg, sf, implies_true]
  · simp only [mul_neg, sg, implies_true]
  · exact fun i => (hf _).trans (by rw [h])
  · exact fun i => (hg _).trans (by rw [h])
  · intro r
    refine Eq.trans ?_ (hc (v * r))
    refine Fintype.sum_equiv (Units.mulLeft w) _ _ fun i => ?_
    rw [mul_add]
    rfl

/-- A surviving label vector cannot support the two reduced vectors. -/
theorem eliminate (s : Labels 21) (hs : survives [3, 7] s) (f g : ZMod 21 → K)
    (sf : ∀ i, f (-i) = f i) (sg : ∀ i, g (-i) = g i)
    (hf : ∀ i, f i ≠ 0 ↔ s (fold 21 i.val) = high)
    (hg : ∀ i, g i ≠ 0 ↔ s (fold 21 i.val) = low)
    (hc : ∀ r, ∑ j, f (j + r) * g j = 0) : False := by
  obtain ⟨u, hu, rfl | rfl⟩ := (classification s).mp hs
  · exact eliminate_reindexed u hu f g sf sg hf hg hc
  apply eliminate_reindexed u hu g f sg sf
  · intro i
    rw [hg, label, invert]
    cases reindex u representative (fold 21 i.val) <;> decide
  · intro i
    rw [hf, label, invert]
    cases reindex u representative (fold 21 i.val) <;> decide
  · intro r
    refine Eq.trans ?_ (hc (-r))
    refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun i => ?_
    simp [mul_comm]

end A36.Cycle21
