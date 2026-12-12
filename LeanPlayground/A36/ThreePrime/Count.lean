module

public import LeanPlayground.A36.Weight
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A support obstruction for the three rows of a `3 × p` array

The three frequency slices have sizes `a, b, b`. The bound on each nonempty
row forces `a > p/2`, hence `4*b ≤ p+1`. The difference of any two distinct rows
with nonempty union must then occupy more than three quarters of the columns.
This rules out an empty row, and summing over all three pairs gives a contradiction.
-/

@[expose] public section

namespace A36.ThreePrime
open Finset
open scoped Classical

variable {K : Type*} [Field K] {p : ℕ} [NeZero p]

theorem weight_grid (F : ZMod 3 → ZMod p → K) :
    weight (Function.uncurry F) = weight (F 0) + weight (F 1) + weight (F 2) := by
  simp only [weight, card_filter, Fintype.sum_prod_type, Function.uncurry_apply_pair]
  rw [show (univ : Finset (ZMod 3)) = {0, 1, 2} by decide +kernel,
    sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc]
  rfl

theorem weight_le_of_col (F : ZMod 3 → ZMod p → K)
    (hcol : ∀ r s j, F r j ≠ 0 → F s j ≠ 0 → r = s) :
    weight (Function.uncurry F) ≤ p := by
  calc
    _ ≤ #(univ : Finset (ZMod p)) := by
      apply card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
      rintro ⟨r, j⟩ hr ⟨s, k⟩ hs (h : j = k)
      subst k
      exact Prod.ext (hcol r s j (mem_filter.mp hr).2 (mem_filter.mp hs).2) rfl
    _ = p := by rw [card_univ, ZMod.card]

private theorem diff_le (f g : ZMod p → K) :
    weight (fun j => f j - g j) ≤ weight f + weight g := by
  unfold weight
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro j hj
  simp only [mem_union, mem_filter, mem_univ, true_and] at hj ⊢
  by_cases h : f j = 0
  · exact Or.inr (fun h' => hj (by rw [h, h', sub_zero]))
  · exact Or.inl h

/-- Row and difference bounds obtained from root multiplicities cannot coexist
with the sparse row and column bounds on the original side. -/
theorem count (F : ZMod 3 → ZMod p → K) (a b : ℕ)
    (hodd : p % 2 = 1) (hpos : ∃ r j, F r j ≠ 0)
    (hrow : ∀ r, 2 * weight (F r) ≤ p)
    (hcol : ∀ r s j, F r j ≠ 0 → F s j ≠ 0 → r = s)
    (hsize : a + 2 * b ≤ p + 2)
    (hr : ∀ r, (∃ j, F r j ≠ 0) → p + 1 ≤ weight (F r) + max a b)
    (hd : ∀ r s, (∃ j, F r j ≠ F s j) →
      p + 1 ≤ weight (fun j => F r j - F s j) + b) : False := by
  obtain ⟨i, j, hij⟩ := hpos
  have hb : 4 * b ≤ p + 1 := by
    have := hr i ⟨j, hij⟩
    have := hrow i
    omega
  have pair (r s : ZMod 3) (hne : r ≠ s) (hne' : ∃ j, F r j ≠ 0) :
      p + 1 ≤ weight (F r) + weight (F s) + b := by
    obtain ⟨k, hk⟩ := hne'
    have hdiff : F r k ≠ F s k := fun he =>
      hne (hcol r s k hk (he ▸ hk))
    exact (hd r s ⟨k, hdiff⟩).trans (Nat.add_le_add_right (diff_le _ _) _)
  have nonempty (s : ZMod 3) : ∃ k, F s k ≠ 0 := by
    by_cases e : i = s
    · exact ⟨j, e ▸ hij⟩
    have h := pair i s e ⟨j, hij⟩
    have := hrow i
    have hcard : 0 < weight (F s) := by omega
    obtain ⟨k, hk⟩ := card_pos.mp hcard
    exact ⟨k, (mem_filter.mp hk).2⟩
  have h01 := pair 0 1 (by decide) (nonempty 0)
  have h02 := pair 0 2 (by decide) (nonempty 0)
  have h12 := pair 1 2 (by decide) (nonempty 1)
  have htotal := weight_le_of_col F hcol
  rw [weight_grid] at htotal
  omega

omit [NeZero p] in
/-- Every nonzero entry belongs to one progression of length `p`. -/
theorem nonempty_block {d : ℕ} [NeZero (d * p)] (F : ZMod 3 → ZMod (d * p) → K)
    (hpos : ∃ r j, F r j ≠ 0) :
    ∃ s < d, ∃ (r : ZMod 3) (i : ZMod p), F r ↑(s + d * i.val) ≠ 0 := by
  obtain ⟨r, j, h⟩ := hpos
  have hd : 0 < d := Nat.pos_of_mul_pos_right (NeZero.pos (d * p))
  have hlt : j.val / d < p := (Nat.div_lt_iff_lt_mul hd).mpr
    (by rw [Nat.mul_comm p d]; exact j.val_lt)
  refine ⟨j.val % d, Nat.mod_lt _ hd, r, ↑(j.val / d), ?_⟩
  rwa [ZMod.val_natCast_of_lt hlt, Nat.mod_add_div, ZMod.natCast_zmod_val]

/-- The three upward roundings together lose at most two units. -/
theorem round_size {p d a b : ℕ} (hd : 0 < d) (h : a + 2 * b ≤ d * p) :
    (a + d - 1) / d + 2 * ((b + d - 1) / d) ≤ p + 2 := by
  have ha := Nat.div_mul_le_self (a + d - 1) d
  have hb := Nat.div_mul_le_self (b + d - 1) d
  apply Nat.le_of_lt_succ
  apply (Nat.mul_lt_mul_right hd).mp
  rw [Nat.add_mul, Nat.mul_assoc, Nat.succ_mul (p + 2), Nat.add_mul p, Nat.mul_comm p d]
  omega

/-- Divide the multiplicity by `d` and round the support size upwards. -/
theorem round_sub {p d m : ℕ} (hd : 0 < d) :
    p - (m + d - 1) / d = (d * p - m) / d := by
  have hu := Nat.div_mul_le_self (m + d - 1) d
  have hl := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self ((m + d - 1) / d))
  rw [Nat.succ_mul] at hl
  apply Nat.le_antisymm
  · rw [Nat.le_div_iff_mul_le hd, Nat.sub_mul, Nat.mul_comm p d]
    omega
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hd, Nat.succ_mul, Nat.sub_mul, Nat.mul_comm p d]
    omega

end A36.ThreePrime
