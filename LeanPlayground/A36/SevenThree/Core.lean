module

public import LeanPlayground.A36.SevenThree.Single
public import LeanPlayground.A36.SevenThree.Minor
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Two moments on a seven-by-three block

A single high mode is ruled out by Frobenius. Two high modes use
enough of the available weight that at most three modes can survive
in either moment. At least three rows have the same column label.
Eliminating that label gives three zeros and forces the entire
combination to vanish by the three-mode bound.
-/

@[expose] public section

namespace A36.SevenThree

open Finset
open scoped Classical

variable {K : Type*} [Field K] [CharP K 3] {w : K}

private theorem few_modes {d : ℕ} (hd : d ≤ 3) (T : ZMod 7 → ℕ)
    (hsum : ∑ l, T l ≤ 7 * d) (a b : ZMod 7) (hab : a ≠ b)
    (ha : 2 * d < T a) (hb : 2 * d < T b) :
    #{l | d < T l} ≤ 3 := by
  let S := univ.filter fun l => d < T l
  have habS : ({a, b} : Finset (ZMod 7)) ⊆ S := by
    intro l hl
    rcases mem_insert.mp hl with rfl | hl
    · exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    obtain rfl := mem_singleton.mp hl
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  have hbound : #S * (d + 1) + 2 * d ≤ 7 * d := by
    calc
      _ = ∑ l ∈ S, ((d + 1) + if l ∈ ({a,b} : Finset (ZMod 7)) then d else 0) := by
        rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr habS,
          sum_const, sum_const, card_pair hab]
        simp
      _ ≤ ∑ l ∈ S, T l := by
        refine sum_le_sum fun i hi => ?_
        have := (mem_filter.mp hi).2
        split
        · rename_i h
          simp only [mem_insert, mem_singleton] at h
          rcases h with rfl|rfl <;> omega
        · omega
      _ ≤ _ := (sum_le_sum_of_subset (subset_univ _)).trans hsum
  change #S ≤ 3
  by_contra! hn
  have := Nat.mul_le_mul_right (d + 1) (show 4 ≤ #S from hn)
  omega

/-- At least two zeroth-moment modes and four first-moment modes must be allowed. -/
theorem survivors {d : ℕ} (hw : IsPrimitiveRoot w 7)
    (T : ZMod 7 → ℕ) (hsum : ∑ l, T l ≤ 7 * d)
    (x : ZMod 7 → K) (σ : ZMod 7 → ZMod 3)
    (hx : ∃ r, x r ≠ 0) (hσ : ∀ j, #{r : ZMod 7 | x r ≠ 0 ∧ σ r = j} ≤ 3)
    (h0 : ∀ l, T l ≤ 2 * d → ∑ r, x r * w ^ (l.val * r.val) = 0)
    (h1 : ∀ l, T l ≤ d → ∑ r, (x r * (↑(σ r).val : K)) * w ^ (l.val * r.val) = 0) :
    ∃ a b : ZMod 7, a ≠ b ∧ 2 * d < T a ∧ 2 * d < T b ∧ 4 ≤ #{l | d < T l} := by
  obtain ⟨a, ha⟩ : ∃ a, 2 * d < T a := by
    by_contra! h
    obtain ⟨r, hr⟩ := hx
    have he := inv7 hw x r
    simp only [fun l => h0 l (h l), zero_mul, sum_const_zero] at he
    have h7 : (7 : K) ≠ 0 := by
      exact_mod_cast (mt (CharP.cast_eq_zero_iff K 3 7).mp (by decide : ¬ 3 ∣ 7))
    exact (mul_ne_zero hr h7) he.symm
  by_cases h : ∃ b, a ≠ b ∧ 2 * d < T b
  case neg =>
    exfalso
    refine single hw T hsum x σ hx hσ h1 a ha (fun l hl => h0 l ?_)
    exact le_of_not_gt (fun hlt => h ⟨l, hl.symm, hlt⟩)
  obtain ⟨b, hab, hb⟩ := h
  refine ⟨a, b, hab, ha, hb, ?_⟩
  by_contra! hlt
  have hsmall : #{l | d < T l} ≤ 3 := Nat.le_of_lt_succ hlt
  have dense (y : ZMod 7 → K)
      (hy : ∀ l, T l ≤ d → ∑ r, y r * w ^ (l.val * r.val) = 0) :
      (∀ j, y j = 0) ∨ 5 ≤ weight y := by
    apply minor hw y
    refine le_trans (card_le_card ?_) hsmall
    intro l hl
    exact mem_filter.mpr ⟨mem_univ _, lt_of_not_ge fun h => (mem_filter.mp hl).2 (hy l h)⟩
  obtain ⟨j, hj⟩ : ∃ j, 2 < #{r | σ r = j} := by
    by_contra! hsmall
    have htotal : ∑ j, #{r | σ r = j} = 7 := by
      simp only [card_filter]
      rw [sum_comm]
      simp [ZMod.card]
    have hle := sum_le_sum (s := univ) (fun j _ => hsmall j)
    rw [htotal, sum_const, card_univ, ZMod.card] at hle
    exact (by decide : ¬ 7 ≤ 3 • (2 : ℕ)) hle
  let y (r : ZMod 7) := x r * (↑(σ r).val : K) - x r * (↑j.val : K)
  have hy : ∀ r, y r = 0 := by
    have hwgt : weight y < 5 := by
      have hc := card_filter_add_card_filter_not (s := univ) (fun i => σ i = j)
      rw [card_univ, ZMod.card] at hc
      have hle : weight y ≤ #{r | ¬ σ r = j} := by
        apply card_le_card
        intro r hr
        refine mem_filter.mpr ⟨mem_univ _, fun he => (mem_filter.mp hr).2 ?_⟩
        simp [y, he]
      omega
    refine (dense y ?_).resolve_right hwgt.not_ge
    intro l hl
    simp only [y, sub_mul, sum_sub_distrib, h1 l hl]
    simp_rw [mul_right_comm (x _) (↑j.val : K), ← sum_mul, h0 l (by omega), zero_mul, sub_zero]
  have hxw : 5 ≤ weight x :=
    (dense x (fun l hl => h0 l (by omega))).resolve_left (not_forall.mpr hx)
  have hxle : weight x ≤ #{r | x r ≠ 0 ∧ σ r = j} := by
    apply card_le_card
    intro r hr
    have hxr := (mem_filter.mp hr).2
    refine mem_filter.mpr ⟨mem_univ _, hxr, ?_⟩
    apply ZMod.val_injective 3
    apply CharP.natCast_injOn_Iio K 3 (σ r).val_lt j.val_lt
    exact mul_left_cancel₀ hxr (sub_eq_zero.mp (hy r))
  exact (by decide : ¬ 5 ≤ 3) (hxw.trans (hxle.trans (hσ j)))

/-- Two simultaneous moment conditions cannot fit the Fourier budget
for a block count at most three. -/
theorem impossible {d : ℕ} (hd : d ≤ 3) (hw : IsPrimitiveRoot w 7)
    (T : ZMod 7 → ℕ) (hsum : ∑ l, T l ≤ 7 * d)
    (x : ZMod 7 → K) (σ : ZMod 7 → ZMod 3)
    (hx : ∃ r, x r ≠ 0) (hσ : ∀ j, #{r : ZMod 7 | x r ≠ 0 ∧ σ r = j} ≤ 3)
    (h0 : ∀ l, T l ≤ 2 * d → ∑ r, x r * w ^ (l.val * r.val) = 0)
    (h1 : ∀ l, T l ≤ d → ∑ r, (x r * (↑(σ r).val : K)) * w ^ (l.val * r.val) = 0) :
    False := by
  obtain ⟨a, b, hab, ha, hb, hlarge⟩ := survivors hw T hsum x σ hx hσ h0 h1
  have hsmall := few_modes hd T hsum a b hab ha hb
  omega

end A36.SevenThree
