module

public import LeanPlayground.A36.Cycle65.Interpolation
public import LeanPlayground.A36.Cycle65.Cases
public import LeanPlayground.A36.Cycle65.Independent
import LeanPlayground.A36.ThreePrime.Rows
import Mathlib.Tactic.Ring

/-!
# Excluding a zero mode of width eleven

A pair of opposite rows sharing a support of size at most four must
coincide, by the width bound on row differences. On at least two
columns these rows fill the available support, so the difference of
the two narrow modes vanishes there. A width of at most two forces
it to vanish everywhere. Thus both opposite pairs coincide.
-/

@[expose] public section

namespace A36.Cycle65

open Finset FiveRows FiveThree Polynomial PrimePower
open scoped Classical

variable {K : Type*} [Field K] [CharP K 13] {w : K}

omit [CharP K 13] in
private theorem two_mode_difference (hw : IsPrimitiveRoot w 5)
    (v : ZMod 5 → K) :
    (∑ r : ZMod 5, v r * w ^ ((2 : ZMod 5).val * r.val)) -
    (∑ r : ZMod 5, v r * w ^ ((-2 : ZMod 5).val * r.val)) =
    (v 1 - v (-1)) * sine hw 2 + (v 2 - v (-2)) * sine hw (-1) := by
  rw [show (univ : Finset (ZMod 5)) = {0,1,-1,2,-2} by decide]
  simp only [sum_insert (show (0 : ZMod 5) ∉ ({1,-1,2,-2} : Finset _) by decide),
    sum_insert (show (1 : ZMod 5) ∉ ({-1,2,-2} : Finset _) by decide),
    sum_insert (show (-1 : ZMod 5) ∉ ({2,-2} : Finset _) by decide),
    sum_insert (show (2 : ZMod 5) ∉ ({-2} : Finset _) by decide),
    sum_singleton, ← chi_mul hw, sine, mul_zero, neg_mul, mul_neg, mul_one, neg_neg,
    show (2 : ZMod 5) * 2 = -1 by decide]
  ring_nf

private theorem narrow_diff (u v : ZMod 13 → K) (hu : width u = 2) (hv : width v = 2)
    (hz : 2 ≤ #{j | u j = v j}) : ∀ j, u j = v j := by
  have hd : (X - 1) ^ (13 - 2 : ℕ) ∣ poly (fun j => u j - v j) := by
    have he : poly (fun j => u j - v j) = poly u - poly v := by
      simp only [poly, map_sub, sub_mul, sum_sub_distrib]
    rw [he]
    exact dvd_sub ((width_le_iff _ _).mp hu.le) ((width_le_iff _ _).mp hv.le)
  intro j
  by_contra h
  have hwt := ThreePrime.row_weight ⟨j, sub_ne_zero.mpr h⟩ hd
  have hsum := card_filter_add_card_filter_not (s := univ) (fun j => u j = v j)
  rw [card_univ, ZMod.card] at hsum
  have he : weight (fun j => u j - v j) = #{j | ¬ u j = v j} := by
    apply congrArg Finset.card
    ext
    simp [sub_eq_zero]
  rw [he] at hwt
  omega

/-- The `(11,5,2)` widths contradict the given support configuration. -/
theorem eleven (w : K) (hw : IsPrimitiveRoot w 5) (B : ZMod 5 → ZMod 13 → K)
    (hA : ∀ l : ZMod 5, (if l = 0 then 11 else if l = 1 ∨ l = 4 then 5 else 2) =
      width (fun j => ∑ r, B r j * w^(l.val*r.val)))
    (_hsym : ∀ r j, B (-r) (-j) = B r j) (_hr : ∀ r, weight (B r) ≤ 6)
    (hc : ∀ j, weight (fun r => B r j) ≤ 2)
    (hh : let S := fun j => (univ.filter fun r => B r j ≠ 0)
          ((m S 1 ≤ 4 ∧ 2 ≤ m S 1 ∧ ∀ j, 1 ∈ S j ↔ -1 ∈ S j) ∨
           (m S 2 ≤ 4 ∧ 2 ≤ m S 2 ∧ ∀ j, 2 ∈ S j ↔ -2 ∈ S j)) ∧
          m S 0 + m S 1 + m S 2 > 13) : False := by
  let S := fun j => (univ.filter fun r => B r j ≠ 0)
  have hmem (r j) : r ∈ S j ↔ B r j ≠ 0 := by simp [S]
  let A (l : ZMod 5) := if l = 0 then 11 else if l = 1 ∨ l = 4 then 5 else 2
  let Y (l : ZMod 5) (j : ZMod 13) := ∑ r, B r j * w^(l.val*r.val)
  have same (r : ZMod 5) (hle : m S r ≤ 4) (hs : ∀ j, r ∈ S j ↔ -r ∈ S j) :
      ∀ j, B r j = B (-r) j := by
    let c (i : ZMod 5) : K := (if i = r then 1 else 0) - (if i = -r then 1 else 0)
    have hd := ThreePrime.combination hw hw.neZero'.out B A
      (fun l => (width_le_iff _ _).mp (hA l).ge) c 5 (by
        intro l hl
        by_cases he : l = 0
        · simp [he, c, Finset.sum_sub_distrib]
        · simp [A, he] at hl; split at hl <;> omega)
    have hdiff : (X - 1) ^ (13 - 5 : ℕ) ∣ poly (fun j => B r j - B (-r) j) := by
      simpa [c, sub_mul, Finset.sum_sub_distrib] using hd
    intro j
    by_contra hn
    have hwt := ThreePrime.row_weight ⟨j, sub_ne_zero.mpr hn⟩ hdiff
    have hc' : weight (fun i => B r i - B (-r) i) ≤ m S r := by
      apply card_le_card
      intro i hi
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra hr
      exact (mem_filter.mp hi).2 (by
        change B r i - B (-r) i = 0
        rw [not_ne_iff.mp (mt (hmem r i).mpr hr),
          not_ne_iff.mp (mt (hmem _ i).mpr (mt (hs i).mpr hr)), sub_zero])
    omega
  have hcard (j) :
      (if B 0 j ≠ 0 then 1 else 0) + ((if B 1 j ≠ 0 then 1 else 0) +
      ((if B (-1) j ≠ 0 then 1 else 0) + ((if B 2 j ≠ 0 then 1 else 0) +
      (if B (-2) j ≠ 0 then 1 else 0)))) ≤ (2 : ℕ) := by
    have h := hc j
    rw [weight, card_filter, show (univ : Finset (ZMod 5)) = {0,1,-1,2,-2} by decide,
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_singleton] at h
    exact h
  have hY (j : ZMod 13) : Y 2 j - Y (-2) j =
      (B 1 j - B (-1) j) * sine hw 2 + (B 2 j - B (-2) j) * sine hw (-1) :=
    two_mode_difference hw (fun r => B r j)
  have hb (h : 2 ≤ #{j | Y 2 j = Y (-2) j}) : ∀ j, Y 2 j = Y (-2) j := by
    apply narrow_diff _ _ _ _ h
    · exact (hA 2).symm
    · exact (hA (-2)).symm
  obtain ⟨hcse, hgt⟩ := hh
  have pairs : (∀ j, B 1 j = B (-1) j) ∧ ∀ j, B 2 j = B (-2) j := by
    rcases hcse with ⟨hle, hlo, hs⟩|⟨hle, hlo, hs⟩
    · have h1 := same 1 hle hs
      refine ⟨h1, ?_⟩
      have he : ∀ j, Y 2 j = Y (-2) j := by
        apply hb
        refine hlo.trans (card_le_card ?_)
        intro j hj
        have hn := (hmem 1 j).mp (mem_filter.mp hj).2
        have ht := hcard j
        rw [← h1 j] at ht
        have ha : B 2 j = 0 := by
          by_contra hnew
          simp only [ite_eq_left hn, ite_eq_left (show (_ : K) ≠ 0 from hnew)] at ht
          omega
        have hb : B (-2) j = 0 := by
          by_contra hnew
          simp only [ite_eq_left hn, ite_eq_left (show (_ : K) ≠ 0 from hnew)] at ht
          omega
        refine mem_filter.mpr ⟨mem_univ _, sub_eq_zero.mp ?_⟩
        simp [hY, h1 j, ha, hb]
      intro j
      have h := hY j
      rw [he, sub_self, h1 j, sub_self, zero_mul, zero_add] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right (sine_ne hw (by decide)))
    · have h2 := same 2 hle hs
      refine ⟨?_, h2⟩
      have he : ∀ j, Y 2 j = Y (-2) j := by
        apply hb
        refine hlo.trans (card_le_card ?_)
        intro j hj
        have hn := (hmem 2 j).mp (mem_filter.mp hj).2
        have ht := hcard j
        rw [← h2 j] at ht
        have ha : B 1 j = 0 := by
          by_contra hnew
          simp only [ite_eq_left hn, ite_eq_left (show (_ : K) ≠ 0 from hnew)] at ht
          omega
        have hb : B (-1) j = 0 := by
          by_contra hnew
          simp only [ite_eq_left hn, ite_eq_left (show (_ : K) ≠ 0 from hnew)] at ht
          omega
        refine mem_filter.mpr ⟨mem_univ _, sub_eq_zero.mp ?_⟩
        simp [hY, h2 j, ha, hb]
      intro j
      have h := hY j
      rw [he, sub_self, h2 j, sub_self, zero_mul, add_zero] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right (sine_ne hw (by decide)))
  apply hgt.not_ge
  change m S 0 + m S 1 + m S 2 ≤ 13
  simp only [m, card_filter, hmem, ← sum_add_distrib]
  calc
    _ ≤ ∑ _ : ZMod 13, 1 := by
      refine sum_le_sum fun j _ => ?_
      have h := hcard j
      rw [← pairs.1 j, ← pairs.2 j] at h
      split_ifs at * <;> omega
    _ = 13 := by simp [ZMod.card]

end A36.Cycle65
