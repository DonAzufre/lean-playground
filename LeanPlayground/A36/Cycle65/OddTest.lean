module

public import LeanPlayground.A36.Cycle65.Interpolation
public import LeanPlayground.A36.Cycle65.Independent
import LeanPlayground.A36.ThreePrime.Rows
import Mathlib.Tactic.Ring

/-! # Oddness of a row of width eight

If the even part is a nonzero multiple of the square of the column
index, then exactly one position in each opposite pair is occupied.
Its six signs must annihilate both the third and fifth moments. A
finite calculation in the prime field rules out all 64 choices.
-/

@[expose] public section

namespace A36.Cycle65

open Finset Polynomial FiveRows
open scoped Classical

variable {K : Type*} [Field K] [CharP K 13]

private def node (i : Fin 6) : ZMod 13 := ↑(i.val + 1 : ℕ)

private theorem no_signs (s : Fin 6 → ZMod 13) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (h3 : ∑ i, s i * node i ^ 3 = 0) (h5 : ∑ i, s i * node i ^ 5 = 0) : False := by
  let t (b : Bool) : ZMod 13 := if b then 1 else -1
  have aux : ∀ a b c d e f : Bool,
      let r : Fin 6 → ZMod 13 := ![t a, t b, t c, t d, t e, t f]
      (∑ i, r i * node i ^ 3) = 0 → (∑ i, r i * node i ^ 5) = 0 → False := by
    decide +kernel
  choose b hb using fun i => show ∃ b, s i = t b by
    rcases hs i with h|h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  have he : s = ![t (b 0), t (b 1), t (b 2), t (b 3), t (b 4), t (b 5)] := by
    funext i
    rw [hb]
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  rw [he] at h3 h5
  exact aux (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) h3 h5

private theorem odd_moment (v : ZMod 13 → K) (hw : width v ≤ 8)
    (m : ℕ) (hm : m = 1 ∨ m = 3) :
    ∑ i, (ZMod.castHom (dvd_refl 13) K (node i)) ^ m * (v (node i) - v (-node i)) = 0 := by
  let f := ZMod.castHom (dvd_refl 13) K
  have hv (j : ZMod 13) : v j = ∑ k ∈ range 8, (interpolant v).coeff k * (f j) ^ k := by
    rw [← eval_eq_sum_range' (natDegree_lt v 8 (by decide) hw), ← eval_interpolant v j]
    simp only [f, ZMod.castHom_apply, ZMod.cast_eq_val]
  have hn (k : ℕ) (hk : k < 8) :
      ∑ i, node i ^ m * (node i ^ k - (-node i) ^ k) = 0 := by
    rcases hm with rfl | rfl
    · exact (by decide +kernel : ∀ k : Fin 8, ∑ i, node i ^ 1 *
        (node i ^ k.val - (-node i) ^ k.val) = 0) ⟨k,hk⟩
    · exact (by decide +kernel : ∀ k : Fin 8, ∑ i, node i ^ 3 *
        (node i ^ k.val - (-node i) ^ k.val) = 0) ⟨k,hk⟩
  simp_rw [hv, ← sum_sub_distrib, Finset.mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun k hk => ?_
  have h := congrArg f (hn k (mem_range.mp hk))
  rw [map_zero] at h
  rw [← mul_zero ((interpolant v).coeff k), ← h, map_sum, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_sub, map_pow, f]
  ring

omit [CharP K 13] in
private theorem weight_neg (v : ZMod 13 → K) : weight (fun j => v (-j)) = weight v := by
  simp only [weight, card_filter]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)

omit [CharP K 13] in
theorem disjoint_zero (v : ZMod 13 → K) (hw : weight v ≤ 6) :
    ∃ j, v j = 0 ∧ v (-j) = 0 := by
  let S := univ.filter fun j => v j ≠ 0
  let T := univ.filter fun j => v (-j) ≠ 0
  have hh : #(S ∪ T) < #(univ : Finset (ZMod 13)) := by
    have hS : #S ≤ 6 := hw
    have hT : #T ≤ 6 := (weight_neg v).trans_le hw
    rw [card_univ, ZMod.card]
    exact (card_union_le _ _).trans_lt (by omega)
  obtain ⟨j, _, hj⟩ := exists_mem_notMem_of_card_lt_card hh
  exact ⟨j, by simpa [S, T] using hj⟩

theorem quadratic_impossible (v : ZMod 13 → K) (hw : width v ≤ 8) (hs : weight v ≤ 6)
    (d : K) (hd : ∀ j, v j + v (-j) = d * (j.val : K) ^ 2) :
    ∀ j, v (-j) = -v j := by
  by_cases h : d = 0
  · exact fun j => add_eq_zero_iff_eq_neg'.mp (by rw [hd, h, zero_mul])
  exfalso
  have hd' (j : ZMod 13) :
      v j + v (-j) = d * ZMod.castHom (dvd_refl 13) K j ^ 2 := by
    simpa only [ZMod.castHom_apply, ZMod.cast_eq_val] using hd j
  let S := univ.filter fun j => v j ≠ 0
  let T := univ.filter fun j => v (-j) ≠ 0
  have he : ∀ j, v j = 0 ∨ v (-j) = 0 := by
    have hsub : (univ : Finset (ZMod 13)).erase 0 ⊆ S ∪ T := by
      intro j hj
      have hne : ZMod.castHom (dvd_refl 13) K j ≠ 0 :=
        (map_ne_zero_iff _ (ZMod.castHom_injective K)).mpr (mem_erase.mp hj).1
      have hh := (hd' j).symm ▸ mul_ne_zero h (pow_ne_zero 2 hne)
      by_contra hn
      simp [S, T] at hn
      rw [hn.1, hn.2, add_zero] at hh
      exact hh rfl
    have hle := card_le_card hsub
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at hle
    have hS : #S ≤ 6 := hs
    have hT : #T ≤ 6 := (weight_neg v).trans_le hs
    have hU := card_union_add_card_inter S T
    have hi : S ∩ T = ∅ := card_eq_zero.mp (by omega)
    intro j
    by_contra! hh
    have hj : j ∈ S ∩ T := by simp [S,T,hh]
    rw [hi] at hj
    exact notMem_empty _ hj
  let s (i : Fin 6) : ZMod 13 := if v (node i) = 0 then -1 else 1
  have hm (m : ℕ) (hm : m = 1 ∨ m = 3) : ∑ i, s i * node i ^ (m + 2) = 0 := by
    apply ZMod.castHom_injective K
    rw [map_zero]
    apply mul_left_cancel₀ h
    rw [mul_zero, ← odd_moment v hw m hm, map_sum, Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, pow_add]
    have hn := hd' (node i)
    rcases he (node i) with h1|h1
    · rw [show s i = -1 from ite_eq_left h1, map_neg, map_one, h1]
      rw [h1, zero_add] at hn
      rw [hn]
      ring
    · have hp : v (node i) ≠ 0 := by
        have hnz := (map_ne_zero_iff _ (ZMod.castHom_injective K)).mpr
          ((by decide : ∀ i, node i ≠ 0) i)
        rw [h1, add_zero] at hn
        exact hn ▸ mul_ne_zero h (pow_ne_zero 2 hnz)
      rw [show s i = 1 from ite_eq_right hp, map_one, h1]
      rw [h1, add_zero] at hn
      rw [hn]
      ring
  exact no_signs s (by intro i; unfold s; split <;> simp)
    (hm 1 (.inl rfl)) (hm 3 (.inr rfl))

end A36.Cycle65
