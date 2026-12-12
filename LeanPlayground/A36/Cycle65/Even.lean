module

public import LeanPlayground.A36.Cycle65.QRSign
public import LeanPlayground.A36.FiveThree.Single
import Mathlib.Tactic.Ring

/-!
# The even part of the narrow five-point mode

In each noncentral column only the two opposite rows in its assigned
pair occur. Adding the reflected mode therefore multiplies the column
sum by a scalar depending only on the quadratic character of the column.
-/

@[expose] public section

namespace A36.Cycle65

open Finset FiveThree
open scoped Classical

variable {K : Type*} [Field K]

/-- The central column can only meet row zero. Other columns can only
meet the prescribed opposite pair. -/
theorem columns (F : ZMod 5 → ZMod 13 → K)
    (hsym : ∀ r j, F (-r) (-j) = F r j)
    (hcol : ∀ j, weight (fun r => F r j) ≤ 2)
    (ε : ZMod 13) (he : ε = 1 ∨ ε = -1)
    (h1 : ∀ j, F 1 j ≠ 0 ↔ j ^ 6 = ε) (h2 : ∀ j, F 2 j ≠ 0 ↔ j ^ 6 = -ε) :
    (∀ r, F r 0 ≠ 0 → r = 0) ∧
    ∀ j : ZMod 13, j ≠ 0 → ∃ s : ZMod 5, (∀ r, F r j ≠ 0 → r = s ∨ r = -s) ∧
      ((s = 1 ∧ j ^ 6 = ε) ∨ (s = 2 ∧ j ^ 6 = -ε)) := by
  have he0 : ε ≠ 0 := by rcases he with rfl | rfl <;> decide
  constructor
  · have hf1 : F 1 0 = 0 := by simpa [Ne, he0.symm] using not_iff_not.mpr (h1 0)
    have hf2 : F 2 0 = 0 := by simpa [Ne, he0] using not_iff_not.mpr (h2 0)
    intro r hr
    rcases (by decide : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = -1 ∨ i = 2 ∨ i = -2) r
      with rfl|rfl|rfl|rfl|rfl
    · rfl
    · contradiction
    · exact False.elim (hr ((show F (-1) 0 = F 1 0 by simpa using hsym 1 0).trans hf1))
    · contradiction
    · exact False.elim (hr ((show F (-2) 0 = F 2 0 by simpa using hsym 2 0).trans hf2))
  intro j hj
  have hp (s : ZMod 5) (hne : s ≠ -s) (hs : F s j ≠ 0) (hs' : F s (-j) ≠ 0) :
      ∀ r, F r j ≠ 0 → r = s ∨ r = -s := by
    have hn : F (-s) j ≠ 0 := by rwa [show F (-s) j = F s (-j) by simpa using hsym s (-j)]
    have heq : ({s,-s} : Finset (ZMod 5)) = ({r | F r j ≠ 0} : Finset (ZMod 5)) := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro t ht
        rcases (show t = s ∨ t = -s by simpa using ht) with rfl | rfl <;> simp [*]
      · rw [card_pair hne]
        exact hcol j
    intro r hr
    have hm : r ∈ ({s,-s} : Finset (ZMod 5)) := by rw [heq]; simp [hr]
    simpa using hm
  have hj6 : j ^ 6 = ε ∨ j ^ 6 = -ε :=
    (by decide : ∀ e j : ZMod 13, e = 1 ∨ e = -1 → j ≠ 0 → j^6=e ∨ j^6= -e) ε j he hj
  have neg6 : (-j) ^ 6 = j ^ 6 := (by decide : ∀ j : ZMod 13, (-j)^6 = j^6) j
  rcases hj6 with h | h
  · exact ⟨1, hp 1 (by decide) ((h1 j).mpr h) ((h1 _).mpr (neg6.trans h)), .inl ⟨rfl,h⟩⟩
  · exact ⟨2, hp 2 (by decide) ((h2 j).mpr h) ((h2 _).mpr (neg6.trans h)), .inr ⟨rfl,h⟩⟩

private theorem signs {w : K} (hw : IsPrimitiveRoot w 5) :
    ∃ v : K, v^2 = 5 ∧
      2 * (chi hw 2 + chi hw (-2)) = -1 + v ∧
      2 * (chi hw 1 + chi hw (-1)) = -1 - v := by
  let A := chi hw 2 + chi hw (-2)
  let B := chi hw 1 + chi hw (-1)
  have hs : A + B = -1 := by
    have h := ortho hw 1
    rw [show (univ : Finset (ZMod 5)) = {0,1,-1,2,-2} by decide,
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_singleton] at h
    simp [show (1 : ZMod 5) ≠ 0 by decide] at h
    apply eq_neg_iff_add_eq_zero.mpr
    unfold A B
    convert h using 1
    ring
  have hm : A * B = -1 := by
    unfold A B
    rw [add_mul, mul_add, mul_add, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
      show (2 + 1 : ZMod 5) = -2 by decide, show (2 + -1 : ZMod 5) = 1 by decide,
      show (-2 + 1 : ZMod 5) = -1 by decide, show (-2 + -1 : ZMod 5) = 2 by decide]
    convert hs using 1
    unfold A B
    ring
  refine ⟨A - B, ?_, ?_, ?_⟩
  · rw [show (A - B)^2 = (A + B)^2 - 4 * (A * B) by ring, hm, hs]
    ring
  · change 2 * A = _
    rw [← hs]
    ring
  · change 2 * B = _
    rw [← hs]
    ring

noncomputable def mode (w : K) (F : ZMod 5 → ZMod 13 → K)
    (l : ZMod 5) (j : ZMod 13) := ∑ r, F r j * w ^ (l.val * r.val)

theorem even_identity (w : K) (hw : IsPrimitiveRoot w 5) (F : ZMod 5 → ZMod 13 → K)
    (hsym : ∀ r j, F (-r) (-j) = F r j)
    (hcol : ∀ j, weight (fun r => F r j) ≤ 2)
    (ε : ZMod 13) (he : ε = 1 ∨ ε = -1)
    (h1 : ∀ j, F 1 j ≠ 0 ↔ j ^ 6 = ε) (h2 : ∀ j, F 2 j ≠ 0 ↔ j ^ 6 = -ε) :
    ∃ v : K, v^2 = 5 ∧ ∀ j : ZMod 13,
      2 * (mode w F 2 j + mode w F 2 (-j)) =
      (if j = 0 then 4 else -1 + v * (qrSign j : K)) * mode w F 0 j := by
  obtain ⟨a, ha, hA, hB⟩ := signs hw
  obtain ⟨hz, hpair⟩ := columns F hsym hcol ε he h1 h2
  let v := if ε = 1 then a else -a
  refine ⟨v, by unfold v; split <;> simp [ha], fun j => ?_⟩
  have href : mode w F 2 (-j) = ∑ r, F r j * chi hw (2 * -r) := by
    unfold mode
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun r => ?_
    rw [Equiv.neg_apply, neg_neg, ← chi_mul hw]
    simp [show F (-r) j = F r (-j) by simpa using hsym r (-j)]
  have hsum : mode w F 2 j = ∑ r, F r j * chi hw (2 * r) := by simp_rw [chi_mul hw]; rfl
  have hzero : mode w F 0 j = ∑ r, F r j := by simp [mode]
  rw [href, hsum, hzero, ← sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun r _ => ?_
  by_cases hr : F r j = 0
  · simp [hr]
  have h : 2 * (chi hw (2 * r) + chi hw (2 * -r)) =
      (if j = 0 then 4 else -1 + v * (qrSign j : K)) := by
    by_cases hj : j = 0
    · subst j
      rw [hz r hr]
      simp
      ring
    obtain ⟨s, hs, ht⟩ := hpair j hj
    rw [ite_eq_right hj]
    have h' : 2 * (chi hw (2 * s) + chi hw (2 * -s)) = -1 + v * (qrSign j : K) := by
      rcases ht with ⟨rfl, hj6⟩ | ⟨rfl, hj6⟩
      · rw [mul_one, mul_neg, mul_one, hA]
        rcases he with rfl|rfl <;> simp [v, qrSign, hj, hj6, show (-1 : ZMod 13) ≠ 1 by decide]
      · rw [show (2 * 2 : ZMod 5) = -1 by decide, mul_neg,
          show (2 * 2 : ZMod 5) = -1 by decide, neg_neg, add_comm (chi hw (-1)), hB]
        rcases he with rfl|rfl <;>
          simp [v, qrSign, hj, hj6, show (-1 : ZMod 13) ≠ 1 by decide, sub_eq_add_neg]
    rcases hs r hr with rfl | rfl
    · exact h'
    · rw [neg_neg, add_comm]
      exact h'
  rw [← h]
  ring

end A36.Cycle65
