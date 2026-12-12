module

public import LeanPlayground.A36.SevenThree.Extremes

/-!
# Valuation bounds from the two quadratic classes

The four nonzero rows each have six maximal entries outside column
zero. Since each row product is one, multiplying its entry in column
zero by `(L * M)^6` gives at most one. The product in column zero now
gives `(L * M)^24 ≤ M`, which makes the opposite extremum sparse in
both directions.
-/

@[expose] public section

namespace A36.Cycle65

open Finset

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {L M : Γ}

private theorem row_bound (v : ZMod 13 → Γ) (hv : ∏ j, v j = 1)
    (hl : ∀ j, L ≤ v j) (ε : ZMod 13) (he : ε = 1 ∨ ε = -1)
    (hm : ∀ j, v j = M ↔ j ^ 6 = ε) :
    (L * M) ^ 6 * v 0 ≤ 1 := by
  let S := univ.filter (fun j : ZMod 13 => j ^ 6 = ε)
  have hs : #S = 6 := by rcases he with rfl|rfl <;> decide +kernel
  have hsub : S ⊆ univ.erase 0 := by
    intro j hj
    have he0 : ε ≠ 0 := by rcases he with rfl|rfl <;> decide
    exact mem_erase.mpr ⟨fun h => he0 (by rw [← (mem_filter.mp hj).2, h, zero_pow (by decide)]),
      mem_univ _⟩
  have hright : M ^ 6 = ∏ j ∈ S, v j := by
    rw [← hs, ← prod_const]
    exact prod_congr rfl (fun j hj => ((hm j).mpr (mem_filter.mp hj).2).symm)
  have hleft : L ^ 6 ≤ ∏ j ∈ univ.erase 0 \ S, v j := by
    have hcard : #(univ.erase 0 \ S) = 6 := by
      rw [card_sdiff_of_subset hsub, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, hs]
    rw [← hcard, ← prod_const]
    exact prod_le_prod₀ (fun _ _ => zero_le) (fun j _ => hl j)
  calc
    _ ≤ (∏ j ∈ univ.erase 0 \ S, v j) * (∏ j ∈ S, v j) * v 0 := by
      rw [mul_pow, hright]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hleft zero_le) zero_le
    _ = 1 := by rw [prod_sdiff hsub, prod_erase_mul _ _ (mem_univ _), hv]

/-- The strict power inequalities give row and column bounds for the
minimum via `SevenThree.few_minima`. -/
theorem extreme_bounds (hL : 0 < L) (hlt : L < M) (hp : 1 ≤ L * M)
    (v : ZMod 5 → ZMod 13 → Γ)
    (hl : ∀ r i, L ≤ v r i) (hm : ∀ r i, v r i ≤ M)
    (hr : ∀ r, ∏ i, v r i = 1) (hc : ∀ i, ∏ r, v r i = 1)
    (hsym : ∀ r j, v (-r) (-j) = v r j)
    (ε : ZMod 13) (he : ε = 1 ∨ ε = -1)
    (h1 : ∀ j : ZMod 13, v 1 j = M ↔ j ^ 6 = ε)
    (h2 : ∀ j : ZMod 13, v 2 j = M ↔ j ^ 6 = -ε) :
    L ^ 7 * M ^ 6 < 1 ∧ L ^ 3 * M ^ 2 < 1 := by
  have hM := hL.trans hlt
  have hbig : 1 < M := by
    by_contra! h
    exact (mul_lt_mul_of_pos_right hlt hM).not_ge
      (((mul_le_of_le_one_right zero_le h).trans h).trans hp)
  have ha := row_bound (v 1) (hr 1) (hl 1) ε he h1
  have he' : -ε = 1 ∨ -ε = -1 := by rcases he with rfl|rfl <;> simp
  have hb := row_bound (v 2) (hr 2) (hl 2) (-ε) he' h2
  have hc0 := hc 0
  rw [show (univ : Finset (ZMod 5)) = {0, 1, 2, -1, -2} by decide,
    prod_insert (by decide), prod_insert (by decide), prod_insert (by decide),
    prod_insert (by decide), prod_singleton] at hc0
  have hs (r) : v (-r) 0 = v r 0 := by simpa only [neg_zero] using hsym r 0
  rw [hs 1, hs 2] at hc0
  have hpow : (L * M) ^ 24 ≤ M := by
    calc
      _ = ((L * M) ^ 6 * v 1 0) ^ 2 * ((L * M) ^ 6 * v 2 0) ^ 2 * v 0 0 := by
        rw [← one_mul ((L * M) ^ 24), ← hc0, show 24 = 6 * 2 * 2 by decide,
          pow_mul, pow_mul]
        simp only [sq]
        ac_rfl
      _ ≤ M := (mul_le_of_le_one_left zero_le
        ((mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hb)).trans
          (pow_le_one₀ zero_le ha))).trans (hm 0 0)
  have hstrict (n : ℕ) (hn : n + 1 < 24) : L ^ (n + 1) * M ^ n < 1 := by
    apply lt_of_mul_lt_mul_right _ hM.le
    rw [mul_assoc, ← pow_succ, ← mul_pow, one_mul]
    rcases hp.eq_or_lt with h|h
    · rwa [← h, one_pow]
    exact (pow_lt_pow_right₀ h hn).trans_le hpow
  exact ⟨hstrict 6 (by decide), hstrict 2 (by decide)⟩

/-- Every row and column of the opposite extremum satisfies the same
sparsity bounds used for the initial reduction. -/
theorem opposite_sparse (hL : 0 < L) (hlt : L < M) (hp : 1 ≤ L * M)
    (v : ZMod 5 → ZMod 13 → Γ)
    (hl : ∀ r i, L ≤ v r i) (hm : ∀ r i, v r i ≤ M)
    (hr : ∀ r, ∏ i, v r i = 1) (hc : ∀ i, ∏ r, v r i = 1)
    (hsym : ∀ r j, v (-r) (-j) = v r j)
    (ε : ZMod 13) (he : ε = 1 ∨ ε = -1)
    (h1 : ∀ j : ZMod 13, v 1 j = M ↔ j ^ 6 = ε)
    (h2 : ∀ j : ZMod 13, v 2 j = M ↔ j ^ 6 = -ε) :
    (∀ r, #{j | v r j = L} ≤ 6) ∧ (∀ j, #{r | v r j = L} ≤ 2) := by
  obtain ⟨hr₀, hc₀⟩ := extreme_bounds hL hlt hp v hl hm hr hc hsym ε he h1 h2
  exact ⟨fun r => Nat.le_of_lt_succ (SevenThree.few_minima (k := 7) (v r) (hr r) (hm r) hr₀),
    fun j => Nat.le_of_lt_succ
      (SevenThree.few_minima (k := 3) (fun r => v r j) (hc j) (fun r => hm r j) hc₀)⟩

end A36.Cycle65
