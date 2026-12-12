module

public import LeanPlayground.A36.ThreePrime.Slices

/-!
# Comparing the two extreme layers in seven rows

Write L and M for the smallest and largest valuations. Two columns
containing three maxima each force six entries of the third column
to be at most 1/(LM). Its product is one, so (LM)^6 ≤ M. This strict
improvement over the bound from a single column makes *both* extrema
sparse, even when the valuations take values in a non-Archimedean group.
-/

@[expose] public section

namespace A36.SevenThree

open Finset

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {L M : Γ}

private theorem product_bound {ι : Type} [Fintype ι] (v : ι → Γ) (hv : ∏ i, v i = 1)
    (hm : ∀ i, v i ≤ M) (S : Finset ι) {k : ℕ} (hk : k ≤ #S)
    (hs : ∀ i ∈ S, v i ≤ L) : 1 ≤ L ^ k * M ^ (Fintype.card ι - k) := by
  classical
  obtain ⟨T, hT, ht⟩ := exists_subset_card_eq hk
  rw [← ht, ← card_compl, ← prod_const, ← prod_const, ← hv, ← prod_mul_prod_compl T]
  exact mul_le_mul (prod_le_prod₀ (fun _ _ => zero_le) (fun i hi => hs i (hT hi)))
    (prod_le_prod₀ (fun _ _ => zero_le) (fun i _ => hm i)) zero_le zero_le

theorem few_minima {n : ℕ} [NeZero n] (v : ZMod n → Γ)
    (hv : ∏ i, v i = 1) (hm : ∀ i, v i ≤ M)
    {k : ℕ} (h : L ^ k * M ^ (n - k) < 1) : #{i | v i = L} < k := by
  by_contra! hc
  have H := product_bound v hv hm _ hc (fun i hi => (mem_filter.mp hi).2.le)
  rw [ZMod.card] at H
  exact h.not_ge H

private theorem third {i j : ZMod 3} (hij : i ≠ j) :
    ∃ k : ZMod 3, i ≠ k ∧ j ≠ k ∧ (univ : Finset (ZMod 3)) = {i,j,k} := by
  exact (by decide +kernel : ∀ i j : ZMod 3, i ≠ j →
    ∃ k : ZMod 3, i ≠ k ∧ j ≠ k ∧ (univ : Finset (ZMod 3)) = {i,j,k}) i j hij

theorem extreme_bounds (hL : 0 < L) (hlt : L < M) (hp : 1 ≤ L * M)
    (v : ZMod 7 → ZMod 3 → Γ)
    (hl : ∀ r i, L ≤ v r i) (hm : ∀ r i, v r i ≤ M)
    (hr : ∀ r, ∏ i, v r i = 1) (hc : ∀ i, ∏ r, v r i = 1)
    {i j : ZMod 3} (hij : i ≠ j)
    (hi : 3 ≤ #{r | v r i = M}) (hj : 3 ≤ #{r | v r j = M}) :
    L ^ 2 * M < 1 ∧ L ^ 4 * M ^ 3 < 1 := by
  have hM := hL.trans hlt
  have h1 : 1 < M := by
    by_contra! h
    exact (mul_lt_mul_of_pos_right hlt hM).not_ge
      (((mul_le_of_le_one_right zero_le h).trans h).trans hp)
  obtain ⟨k, hik, hjk, he⟩ := third hij
  have hr' (r) : v r i * v r j * v r k = 1 := by
    rw [← hr r, he, prod_insert (by simp [hij, hik]), prod_insert (by simp [hjk]),
      prod_singleton, mul_assoc]
  let A := univ.filter (fun r => v r i = M)
  let B := univ.filter (fun r => v r j = M)
  have hdis : Disjoint A B := by
    refine disjoint_left.mpr fun r ha hb => ?_
    have h : M * M * v r k = 1 := by
      simpa only [(mem_filter.mp ha).2, (mem_filter.mp hb).2] using hr' r
    apply h.symm.not_lt
    rw [mul_assoc]
    exact h1.trans_le (le_mul_of_one_le_right hM.le
      (hp.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hl r k) zero_le)))
  have hab : 6 ≤ #(A ∪ B) := by
    rw [card_union_of_disjoint hdis]
    exact Nat.add_le_add hi hj
  have hthird (r) (hrm : r ∈ A ∪ B) : v r k ≤ (L * M)⁻¹ := by
    rw [← mul_one (L * M)⁻¹, le_inv_mul_iff₀ (mul_pos hL hM), ← hr' r]
    apply mul_le_mul_of_nonneg_right _ zero_le
    rcases mem_union.mp hrm with ha | hb
    · rw [(mem_filter.mp ha).2, mul_comm L]
      exact mul_le_mul_of_nonneg_left (hl _ _) zero_le
    · rw [(mem_filter.mp hb).2]
      exact mul_le_mul_of_nonneg_right (hl _ _) zero_le
  have H := product_bound (fun r => v r k) (hc k) (fun r => hm r k) _ hab hthird
  rw [ZMod.card, show 7 - 6 = 1 by decide, pow_one, inv_pow,
    one_le_inv_mul₀ (pow_pos (mul_pos hL hM) _), mul_pow] at H
  have H' : L ^ 6 * M ^ 5 ≤ 1 := by
    apply le_of_mul_le_mul_right _ hM
    rw [mul_assoc, ← pow_succ, one_mul]
    exact H
  have hpow (a : ℕ) (ha : a < 5) : L ^ 6 * M ^ a < 1 :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ h1 ha) (pow_pos hL _)) H'
  have hrow : L ^ 2 * M < 1 := by
    apply (pow_lt_one_iff_of_nonneg zero_le (by decide : 3 ≠ 0)).mp
    rw [mul_pow, ← pow_mul]
    exact hpow 3 (by decide)
  refine ⟨hrow, ?_⟩
  apply (pow_lt_one_iff_of_nonneg zero_le (by decide : 3 ≠ 0)).mp
  calc
    _ = (L ^ 6 * M ^ 4) * (L ^ 6 * M ^ 5) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_mul_mul_comm (L^6) _, ← pow_add, ← pow_add]
    _ < 1 := (mul_le_of_le_one_right zero_le H').trans_lt (hpow 4 (by decide))

end A36.SevenThree
