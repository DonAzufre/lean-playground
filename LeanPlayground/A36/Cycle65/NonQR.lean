module

public import LeanPlayground.A36.Cycle65.Cases
public import LeanPlayground.A36.Cycle65.OddTest
public import LeanPlayground.A36.Cycle65.Coefficient
import LeanPlayground.A36.Cycle65.Eleven
import LeanPlayground.A36.ThreePrime.Rows
import LeanPlayground.A36.ZeroRatio
import Mathlib.Tactic.Ring

/-! # Reducing the surviving configurations to two odd rows

With maximal width nine, the odd parts of both rows are too small
to be nonzero. Both rows would then have to meet the central column.
With maximal width eight, the even parts are constant or quadratic,
and both forms vanish. In the zero-mode case oddness follows directly
from the supports of the columns.
-/

@[expose] public section

namespace A36.Cycle65

open Finset FiveRows Polynomial
open scoped Classical

variable {K : Type*} [Field K] [CharP K 13] {w : K}
  {B : ZMod 5 → ZMod 13 → K} {a b c : ℕ}

private theorem eight_odd (v : ZMod 13 → K) (hw : width v ≤ 8) (hs : weight v = 6)
    (h4 : cf v 4 = 0) (h6 : cf v 6 = 0)
    (h : cf v 2 = 0 ∨ v 0 = 0) : ∀ j, v (-j) = -v j := by
  have hh (j : ZMod 13) : v j + v (-j) = 2 * cf v 0 + 2 * cf v 2 * (j.val : K) ^ 2 := by
    have hn : ((-j).val : K) = -(j.val : K) := by
      simpa only [ZMod.castHom_apply, ZMod.cast_eq_val] using
        map_neg (ZMod.castHom (dvd_refl 13) K) j
    have hd := natDegree_lt v 8 (by decide) hw
    rw [← eval_interpolant v j, ← eval_interpolant v (-j), hn,
      eval_eq_sum_range' hd, eval_eq_sum_range' hd]
    unfold cf at h4 h6 ⊢
    simp only [sum_range_succ, sum_range_zero, h4, h6]
    ring
  rcases h with h|h
  · obtain ⟨i, hi, hi'⟩ := disjoint_zero v hs.le
    have hz := hh i
    rw [hi, hi', h, mul_zero, zero_mul, add_zero, add_zero] at hz
    intro j
    exact add_eq_zero_iff_eq_neg'.mp (by rw [hh, ← hz, h, mul_zero, zero_mul, add_zero])
  have hz := hh 0
  simp only [neg_zero, h, add_zero, ZMod.val_zero, Nat.cast_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hz
  apply quadratic_impossible v hw hs.le (2 * cf v 2)
  intro j
  rw [hh, ← hz, zero_add]

private theorem five_center (v : ZMod 13 → K) (hs : weight v = 5)
    (h : ∀ k, Odd k → 3 ≤ k → cf v k = 0) : v 0 ≠ 0 := by
  let d (j) := v j - v (-j)
  have hd : width d ≤ 2 := by
    apply width_lt_of_coeffs
    intro k hk
    have he : interpolant d = interpolant v - interpolant (fun j => v (-j)) :=
      map_sub (Lagrange.interpolate univ (ZMod.castHom (dvd_refl 13) K))
        v (fun j => v (-j))
    rw [he, coeff_sub]
    change cf v k - cf (fun j => v (-j)) k = 0
    rw [cf_neg]
    rcases Nat.even_or_odd k with he|ho
    · rw [he.neg_one_pow, one_mul, sub_self]
    rw [h _ ho (by have := Nat.odd_iff.mp ho; omega), mul_zero, sub_self]
  have he (j) : v (-j) = v j := by
    by_contra hne
    have hb := ThreePrime.row_weight (p := 13) (u := d)
      ⟨j, sub_ne_zero.mpr (Ne.symm hne)⟩ ((width_le_iff d 2).mp hd)
    have hle : weight d ≤ weight v + weight (fun j => v (-j)) := by
      refine le_trans (card_le_card ?_) (card_union_le _ _)
      intro i hi
      have hne := (mem_filter.mp hi).2
      by_contra hn
      simp at hn
      exact hne (by simp [d, hn.1, hn.2])
    have hv : weight (fun j => v (-j)) = weight v := by
      simp only [weight, card_filter]
      exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
    omega
  have hp := symmetric_filter_parity (n := 13) (by decide) (fun j => v j ≠ 0)
    (fun j => by rw [he])
  change (weight v : ZMod 2) = _ at hp
  intro h0
  rw [hs, ite_eq_right (not_not.mpr h0)] at hp
  exact (by decide : ((5 : ℕ) : ZMod 2) ≠ 0) hp

omit [CharP K 13] in
private theorem third (hc : ∀ j, weight (fun r => B r j) ≤ 2) (j : ZMod 13)
    (h1 : B 1 j ≠ 0) (h1' : B (-1) j ≠ 0) : B 2 j = 0 := by
  by_contra h2
  have hsub : ({1,-1,2} : Finset (ZMod 5)) ⊆ ({r | B r j ≠ 0} : Finset (ZMod 5)) := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> simp [h1, h1', h2]
  exact (by decide : ¬ #({1,-1,2} : Finset (ZMod 5)) ≤ 2) ((card_le_card hsub).trans (hc j))

omit [CharP K 13] in
private theorem zero_rows (hs : ∀ r j, B (-r) (-j) = B r j)
    (hA : Widths w B 0 b c)
    (h0 : ∀ r, B r 0 = 0)
    (hm : ∀ j ≠ 0, ({r | B r j ≠ 0} : Finset (ZMod 5)) = {1, -1} ∨
      ({r | B r j ≠ 0} : Finset (ZMod 5)) = {2, -2}) :
    (∀ j, B 0 j = 0) ∧ (∀ j, B 1 (-j) = -B 1 j) ∧ (∀ j, B 2 (-j) = -B 2 j) := by
  have h (j : ZMod 13) : B 0 j = 0 ∧ B 1 (-j) = -B 1 j ∧ B 2 (-j) = -B 2 j := by
    by_cases hj : j = 0
    · simp [hj, h0]
    have he := (width_zero_iff _).mp (show width (mode w B 0) = 0 from (hA 0).symm) j
    simp only [mode, ZMod.val_zero, zero_mul, pow_zero, mul_one] at he
    rw [show (univ : Finset (ZMod 5)) = {0,1,-1,2,-2} by decide,
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_singleton] at he
    have hz (r : ZMod 5) : B r j = 0 ↔ r ∉ ({i | B i j ≠ 0} : Finset (ZMod 5)) := by simp
    have hn (r) : B r (-j) = B (-r) j := by simpa using (hs (-r) j)
    rw [hn 1, hn 2]
    rcases hm j hj with hm|hm
    · have h0' := (hz 0).mpr (by rw [hm]; decide)
      have h2 := (hz 2).mpr (by rw [hm]; decide)
      have h2' := (hz (-2)).mpr (by rw [hm]; decide)
      rw [h0', h2, h2', add_zero, add_zero, zero_add] at he
      exact ⟨h0', add_eq_zero_iff_eq_neg'.mp he, by simp [h2,h2']⟩
    · have h0' := (hz 0).mpr (by rw [hm]; decide)
      have h1 := (hz 1).mpr (by rw [hm]; decide)
      have h1' := (hz (-1)).mpr (by rw [hm]; decide)
      rw [h0', h1, h1', zero_add, zero_add, zero_add] at he
      exact ⟨h0', by simp [h1,h1'], add_eq_zero_iff_eq_neg'.mp he⟩
  exact ⟨fun j => (h j).1, fun j => (h j).2.1, fun j => (h j).2.2⟩

/-- Of the four configuration types, only the two disjoint odd rows
and their reflections can remain. -/
theorem all_odd (w : K) (hw : IsPrimitiveRoot w 5) (B : ZMod 5 → ZMod 13 → K)
    (a b c : ℕ) (hA : ∀ l : ZMod 5, (if l = 0 then a else if l = 1 ∨ l = 4 then b else c) =
      width (fun j => ∑ r, B r j * w ^ (l.val * r.val)))
    (hsym : ∀ r j, B (-r) (-j) = B r j) (hr : ∀ r, weight (B r) ≤ 6)
    (hc : ∀ j, weight (fun r => B r j) ≤ 2) (hbc : c ≤ b)
    (hodd : a = 0 ∨ Odd a) (ht : a + 2 * b + 2 * c ≤ 26) (hp : 0 < c)
    (hcases : Cases (fun j => {r | B r j ≠ 0}) a b c) :
    (∀ j, B 0 j = 0) ∧ (∀ j, B 1 (-j) = -B 1 j) ∧ (∀ j, B 2 (-j) = -B 2 j) ∧
    weight (B 1) = 6 ∧ weight (B 2) = 6 ∧ (∀ j, B 1 j = 0 ∨ B 2 j = 0) := by
  let S (j : ZMod 13) := ({r | B r j ≠ 0} : Finset (ZMod 5))
  have hm (r) : m S r = weight (B r) := by simp [m, S, weight]
  have hz (h : S 0 = ∅) (r) : B r 0 = 0 := by
    by_contra hn
    have hi : r ∈ S 0 := by simp [S, hn]
    exact notMem_empty _ (h ▸ hi)
  have hW : Widths w B a b c := hA
  suffices (∀ j, B 0 j = 0) ∧ (∀ j, B 1 (-j) = -B 1 j) ∧ (∀ j, B 2 (-j) = -B 2 j) ∧
      weight (B 1) = 6 ∧ weight (B 2) = 6 by
    obtain ⟨h0, h1, h2, hs, ht⟩ := this
    refine ⟨h0, h1, h2, hs, ht, fun j => or_iff_not_imp_left.mpr fun hj => ?_⟩
    apply third hc j hj
    rw [show B (-1) j = B 1 (-j) by simpa using hsym 1 (-j), h1]
    exact neg_ne_zero.mpr hj
  change Cases S a b c at hcases
  rcases hcases with ⟨rfl, h0, h1, h2, hs⟩ | ⟨rfl, h1, h2, h0, hs⟩ |
      ⟨hmax, h1, h2, hc', hne⟩ | ⟨rfl, rfl, rfl, hs⟩
  · obtain ⟨hz', ho1, ho2⟩ := zero_rows hsym hW (hz h0) hs
    exact ⟨hz', ho1, ho2, (hm _).symm.trans h1, (hm _).symm.trans h2⟩
  · rw [hm] at h1 h2 h0
    have he : ∀ j, B 0 j = 0 := by
      intro j
      by_contra hn
      exact (card_pos.mpr (show (univ.filter fun i => B 0 i ≠ 0).Nonempty from
        ⟨j, mem_filter.mpr ⟨mem_univ _, hn⟩⟩)).ne' h0
    have ha : a ≤ 7 := by
      rcases hodd with h|h
      · omega
      have := Nat.odd_iff.mp h
      omega
    have hmin : min a c ≤ 3 := by rcases hs with h|⟨h, h', _⟩ <;> omega
    have H := eight_coeff hw hsym hW he ha (by omega) h1 h2
    have h4 := H 4 (by decide) (by omega)
    have h6 := H 6 (by decide) (by omega)
    have hwidth (r) : width (B r) ≤ 8 := (row_width hw hW hbc r).trans (by omega)
    refine ⟨he, eight_odd _ (hwidth 1) h1 h4.1 h6.1 ?_,
      eight_odd _ (hwidth 2) h2 h4.2 h6.2 ?_, h1, h2⟩
    · exact hs.imp (fun h => (H 2 (by decide) h).1) (fun h => hz h.2.2 _)
    · exact hs.imp (fun h => (H 2 (by decide) h).2) (fun h => hz h.2.2 _)
  · rw [hm] at h1 h2
    have h := nine_coeff hw hsym hW hmax hne hbc hc' h1 h2
    have hh := five_center _ h1 (fun k ho hk => (h k ho hk).1)
    have hh' := five_center _ h2 (fun k ho hk => (h k ho hk).2)
    exact (hh' (third hc 0 hh (by simpa using (hsym 1 0).trans_ne hh))).elim
  · exact (eleven w hw B hA hsym hr hc hs).elim

end A36.Cycle65
