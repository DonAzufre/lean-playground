module

public import LeanPlayground.A36.Weight
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Lifting the two six-element supports to characteristic zero

The two nonzero row pairs exhaust the twelve nonzero columns.
Support cannot shrink when lifting, and the row bound leaves no room
for growth. Only the central entry is undetermined.
-/

@[expose] public section

namespace A36.Cycle65

open Finset
open scoped Classical

variable {K L : Type*} [Field K] [Field L]

private theorem saturated (f : ZMod 13 → K) (ε : ZMod 13) (he : ε = 1 ∨ ε = -1)
    (hsub : ∀ j, j^6 = ε → f j ≠ 0) (hwt : weight f ≤ 6) :
    (∀ j, f j ≠ 0 ↔ j^6 = ε) ∧ weight f = 6 := by
  have hsize : #{j : ZMod 13 | j^6 = ε} = 6 := by
    rcases he with rfl|rfl <;> decide +kernel
  have h : (univ.filter fun j : ZMod 13 => j^6 = ε) = (univ.filter fun j => f j ≠ 0) := by
    refine eq_of_subset_of_card_le ?_ (hwt.trans hsize.ge)
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, hsub j (mem_filter.mp hj).2⟩
  refine ⟨fun j => ?_, by unfold weight; rw [← h, hsize]⟩
  simpa using (show j ∈ (univ.filter fun j => f j ≠ 0) ↔ j ∈ (univ.filter fun j : ZMod 13 => j^6 = ε) from by rw [h])

/-- The two signs determine all entries outside the central row and
force the full support size to be either twenty-four or twenty-five. -/
theorem support (F : ZMod 5 → ZMod 13 → K) (B : ZMod 5 → ZMod 13 → L)
    (hsub : ∀ r j, B r j ≠ 0 → F r j ≠ 0)
    (hr : ∀ r, weight (F r) ≤ 6) (hc : ∀ j, weight (fun r => F r j) ≤ 2)
    (hsym : ∀ r j, F (-r) (-j) = F r j)
    (ε : ZMod 13) (he : ε = 1 ∨ ε = -1)
    (h1 : ∀ j, B 1 j ≠ 0 ↔ j^6 = ε) (h2 : ∀ j, B 2 j ≠ 0 ↔ j^6 = -ε) :
    (∀ j, F 1 j ≠ 0 ↔ j^6 = ε) ∧ (∀ j, F 2 j ≠ 0 ↔ j^6 = -ε) ∧
    (∀ j, j ≠ 0 → F 0 j = 0) ∧
    weight (Function.uncurry F) = if F 0 0 = 0 then 24 else 25 := by
  have he' : -ε = 1 ∨ -ε = -1 := by rcases he with rfl|rfl <;> simp
  obtain ⟨hf1, hwt1⟩ := saturated (F 1) ε he
    (fun j hj => hsub 1 j ((h1 j).mpr hj)) (hr 1)
  obtain ⟨hf2, hwt2⟩ := saturated (F 2) (-ε) he'
    (fun j hj => hsub 2 j ((h2 j).mpr hj)) (hr 2)
  have hpair (j : ZMod 13) (hj : j ≠ 0) : ∃ r : ZMod 5, r ≠ 0 ∧ F r j ≠ 0 ∧ F (-r) j ≠ 0 := by
    have hj' : j^6 = ε ∨ j^6 = -ε :=
      (by decide +kernel : ∀ e j : ZMod 13, e = 1 ∨ e = -1 → j ≠ 0 →
        j^6 = e ∨ j^6 = -e) ε j he hj
    have hneg : (-j)^6 = j^6 := (by decide : ∀ i : ZMod 13, (-i)^6 = i^6) j
    have refl (r : ZMod 5) : F (-r) j = F r (-j) := by simpa using hsym r (-j)
    rcases hj' with h|h
    · exact ⟨1, by decide, (hf1 _).mpr h, by rw [refl, hf1, hneg, h]⟩
    · exact ⟨2, by decide, (hf2 _).mpr h, by rw [refl, hf2, hneg, h]⟩
  have hzero (j : ZMod 13) (hj : j ≠ 0) : F 0 j = 0 := by
    by_contra hn
    obtain ⟨r, hr, h1, h2⟩ := hpair j hj
    have hne : r ≠ -r := (by decide : ∀ i : ZMod 5, i ≠ 0 → i ≠ -i) r hr
    have hsub' : ({0,r,-r} : Finset (ZMod 5)) ⊆ (univ.filter fun s => F s j ≠ 0) := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> simp [*]
    have hb := (card_le_card hsub').trans (hc j)
    simp [hr.symm, hne, Ne.symm (neg_ne_zero.mpr hr)] at hb
  refine ⟨hf1, hf2, hzero, ?_⟩
  have neg (r : ZMod 5) : weight (F (-r)) = weight (F r) := by
    simp only [weight, card_filter]
    symm
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun j => by rw [Equiv.neg_apply, hsym]
  have hw0 : weight (F 0) = if F 0 0 = 0 then 0 else 1 := by
    rw [weight, card_filter, sum_eq_single_of_mem 0 (mem_univ _)]
    · by_cases h : F 0 0 = 0 <;> simp [h]
    · intro j _ hj
      simp [hzero j hj]
  have hw : weight (Function.uncurry F) = ∑ r, weight (F r) := by
    simp only [weight, card_filter, Fintype.sum_prod_type, Function.uncurry_apply_pair]
    rfl
  rw [hw, show (univ : Finset (ZMod 5)) = {0,1,2,-1,-2} by decide,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton, neg 1, neg 2, hwt1, hwt2, hw0]
  split <;> decide

end A36.Cycle65
