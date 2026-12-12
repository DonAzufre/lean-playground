module

public import LeanPlayground.A36.Flags.Capacity
public import LeanPlayground.A36.Flags.Rows
import Mathlib.Tactic.Ring

/-!
# Row counts and complete frequency triples

The three spatial rows inherit the progression bound. Reflection exchanges
the two outer rows. On the frequency side, a slice of size larger than
two thirds of its length must contain at least its excess in complete
triples, counted once per triple.
-/

@[expose] public noncomputable section

namespace A36.Flags

open Finset ThreePrime

/-- Number of points belonging to a complete frequency triple of `T`. -/
def fullThree {n : ℕ} [NeZero n] (T : Finset (ZMod n)) : ℕ :=
  #{j : ZMod n | ∀ k : ZMod 3, j + ↑(n/3) * (k.val : ZMod n) ∈ T}

private theorem translate_grid {q d : ℕ} [NeZero q] [NeZero (d*3)]
    (hc : q.Coprime (d*3)) (l : ZMod q) (j : ZMod (d*3)) (k : ZMod 3) :
    grid hc (l,j) + ↑(q*(d*3)/3) * (k.val : ZMod (q*(d*3))) =
      grid hc (l,j + (d : ZMod (d*3)) * k.val) := by
  rw [show q*(d*3)/3 = q*d by rw [← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide)]]
  rw [grid_apply, grid_apply]
  simp only [Nat.cast_add, Nat.cast_mul]
  rw [show j + (d : ZMod (d*3)) * k.val = ↑(j.val + d*k.val : ℕ) by
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]]
  rw [ZMod.val_natCast, ← Nat.cast_mul q (_ % _), ← Nat.mul_mod_mul_left,
      ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_mul]
  ring

private theorem count_three_le (P : ZMod 3 → Prop) [DecidablePred P] :
    #{k | P k} ≤ 2 + (if ∀ k, P k then 1 else 0) := by
  split
  · exact (card_le_univ _).trans_eq (ZMod.card 3)
  · rename_i h
    have hlt : #{k | P k} < 3 := by
      refine lt_of_lt_of_eq ?_ ((card_univ : #(univ : Finset (ZMod 3)) = _).trans (ZMod.card 3))
      apply card_lt_card
      refine ⟨filter_subset _ _, fun h' => h fun k => (mem_filter.mp (h' (mem_univ k))).2⟩
    omega

/-- Slice excess above the two-thirds threshold, counted in points. -/
theorem excess_le_fullThree {q d : ℕ} [NeZero q] [NeZero (d*3)]
    (hc : q.Coprime (d*3)) (T : Finset (ZMod (q*(d*3)))) :
    3 * (∑ l, (slice hc T l - d*(3+1)/2)) ≤ fullThree T := by
  let P (l : ZMod q) (j : ZMod (d*3)) (k : ZMod 3) :=
    grid hc (l,j) + ↑(q*(d*3)/3) * (k.val : ZMod (q*(d*3))) ∈ T
  have hcard (l : ZMod q) (k : ZMod 3) : #{j | P l j k} = slice hc T l := by
    rw [slice, card_filter, card_filter]
    refine Fintype.sum_equiv (Equiv.addRight ((d : ZMod (d*3)) * k.val)) _ _ fun j => ?_
    simp only [P, translate_grid hc, Equiv.coe_addRight]
    rfl
  have hbound (l : ZMod q) : 3 * (slice hc T l - d*(3+1)/2) ≤
      ∑ j, if ∀ k, P l j k then 1 else 0 := by
    have H := sum_le_sum (s := univ) fun j _ => count_three_le (P l j)
    simp only [card_filter] at H
    rw [sum_comm] at H
    have he (k) : (∑ j, if P l j k then 1 else 0) = slice hc T l :=
      (card_filter _ _).symm.trans (hcard l k)
    simp only [he, sum_add_distrib, sum_const, card_univ, ZMod.card, smul_eq_mul] at H
    omega
  rw [mul_sum, fullThree, card_filter]
  refine (sum_le_sum (fun l _ => hbound l)).trans_eq ?_
  rw [← Fintype.sum_prod_type' (f := fun l j => if ∀ k, P l j k then 1 else 0)]
  exact Fintype.sum_equiv (grid hc) _ _ fun _ => rfl

variable {m : ℕ} [NeZero m]

private theorem pos_progression (i : ZMod 3) (x : ZMod m) (d j : ℕ) :
    pos i (x + (d : ZMod m) * (j : ZMod m)) =
      pos i x + (↑(d*3) : ZMod (m*3)) * (j : ZMod (m*3)) := by
  rw [show x + (d : ZMod m) * ↑j = ↑(x.val + d*j : ℕ) by
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]]
  rw [pos, pos, ZMod.val_natCast, ← Nat.cast_ofNat (R := ZMod (m*3)) (n := 3),
    ← Nat.cast_mul 3 (_ % _), ← Nat.mul_mod_mul_left, Nat.mul_comm 3 m, ZMod.natCast_mod]
  push_cast
  ring

/-- The spatial rows inherit the sparsity condition for every nontrivial
subgroup of the shorter cycle. -/
theorem row_sparse {S : Finset (ZMod (m*3))}
    (hS : ∀ (p d : ℕ) [NeZero p], 1 < p → d * p = m*3 → ∀ x : ZMod (m*3),
      2 * #{j : ZMod p | x + (d : ZMod (m*3)) * (j.val : ZMod (m*3)) ∈ S} ≤ p)
    (i : ZMod 3) :
    ∀ (p d : ℕ) [NeZero p], 1 < p → d * p = m → ∀ x : ZMod m,
      2 * #{j : ZMod p | x + (d : ZMod m) * (j.val : ZMod m) ∈ row S i} ≤ p := by
  intro p d _ hp hd x
  have h := hS p (d*3) hp (by rw [Nat.mul_right_comm, hd]) (pos i x)
  simpa only [row, mem_filter, mem_univ, true_and, pos_progression] using h

/-- Reflection exchanges the outer two spatial rows. -/
theorem row_card {S : Finset (ZMod (m*3))} (he : ∀ j, -j ∈ S ↔ j ∈ S) :
    (row S 0).card + 2 * (row S 1).card = S.card := by
  have h12 : (row S 1).card = (row S 2).card := by
    rw [row, row, card_filter, card_filter]
    let e : ZMod m ≃ ZMod m := (Equiv.neg _).trans (Equiv.subRight 1)
    refine Fintype.sum_equiv e _ _ fun j => ?_
    change (if pos 1 j ∈ S then 1 else 0) = if pos 2 (-j-1) ∈ S then 1 else 0
    simp only [← neg_pos_one, he]
  have h := Fintype.sum_equiv (posEquiv (m := m))
    (fun z => if pos z.1 z.2 ∈ S then 1 else 0 : ZMod 3 × ZMod m → ℕ)
    (fun y => if y ∈ S then 1 else 0 : ZMod (m*3) → ℕ) (fun _ => rfl)
  rw [Fintype.sum_prod_type, ← card_filter, filter_mem_eq_inter, univ_inter,
    show (univ : Finset (ZMod 3)) = {0, 1, 2} by decide +kernel,
    sum_insert (by decide), sum_insert (by decide), sum_singleton,
    ← card_filter, ← card_filter, ← card_filter] at h
  change (row S 0).card + ((row S 1).card + (row S 2).card) = S.card at h
  rwa [← h12, ← two_mul] at h

/-- Counting the first, second, and third occupied slots gives the size
of the whole frequency set. -/
theorem tiles_card (T : Finset (ZMod (m*3))) :
    (tiles T 1).card + (tiles T 2).card + (tiles T 3).card = T.card := by
  have h := Fintype.sum_equiv (freqEquiv (m := m))
    (fun z => if freq z.1 z.2 ∈ T then 1 else 0 : ZMod m × ZMod 3 → ℕ)
    (fun y => if y ∈ T then 1 else 0 : ZMod (m*3) → ℕ) (fun _ => rfl)
  rw [Fintype.sum_prod_type, ← card_filter, filter_mem_eq_inter, univ_inter] at h
  rw [← h, tiles, tiles, tiles, card_filter, card_filter, card_filter,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← card_filter]
  change _ = tile T j
  have ht : tile T j ≤ 3 := (card_le_univ _).trans_eq (ZMod.card 3)
  split_ifs <;> omega

omit [NeZero m] in
private theorem freq_translate (j : ZMod m) (k r : ZMod 3) :
    freq j k + ↑(m*3/3) * (r.val : ZMod (m*3)) = freq j (k+r) := by
  rw [freq, freq, Nat.mul_div_cancel m (by decide), ZMod.val_add,
    ← Nat.cast_mul m (_ % _), ← Nat.mul_mod_mul_left, ZMod.natCast_mod,
    Nat.cast_mul, Nat.cast_add, mul_add, add_assoc]

/-- Every completely occupied frequency triple contributes three points. -/
theorem fullThree_eq (T : Finset (ZMod (m*3))) :
    fullThree T = 3 * (tiles T 3).card := by
  have hfull (j : ZMod m) (k : ZMod 3) :
      (∀ r : ZMod 3, freq j k + ↑(m*3/3) * (r.val : ZMod (m*3)) ∈ T) ↔ 3 ≤ tile T j := by
    simp only [freq_translate]
    constructor
    · intro h
      have he : (univ.filter fun r : ZMod 3 => freq j r ∈ T) = univ := by
        ext r
        simp only [mem_filter, mem_univ, true_and, iff_true]
        simpa only [add_sub_cancel] using h (r-k)
      rw [tile, he, card_univ, ZMod.card]
    · intro h r
      have hu : (univ.filter fun r : ZMod 3 => freq j r ∈ T) = univ :=
        eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, ZMod.card]; exact h)
      exact filter_eq_self.mp hu (k+r) (mem_univ _)
  let P (y : ZMod (m*3)) := ∀ r : ZMod 3, y + ↑(m*3/3) * (r.val : ZMod (m*3)) ∈ T
  have h := Fintype.sum_equiv (freqEquiv (m := m))
    (fun z => if P (freq z.1 z.2) then 1 else 0 : ZMod m × ZMod 3 → ℕ)
    (fun y => if P y then 1 else 0 : ZMod (m*3) → ℕ) (fun _ => rfl)
  rw [Fintype.sum_prod_type] at h
  rw [fullThree, card_filter]
  refine h.symm.trans ?_
  simp only [P, hfull, sum_const, card_univ, ZMod.card, smul_eq_mul, ← mul_sum,
    tiles, card_filter]

end A36.Flags
