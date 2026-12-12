module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Canonical
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.ZMod.Defs

/-!
# Counting extreme values in rows with equal products

The comparison takes place in the value group itself. No embedding into
the reals, logarithm, or Archimedean hypothesis is required.
-/

@[expose] public section

namespace A36.PrimePower

open Finset

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-- Given two rows with the same product, the number of maxima in the
first is at most the number of entries above the minimum in the second. -/
theorem compare_rows {p : ℕ} (a b : ℕ → Γ) {L M : Γ}
    (hL : 0 < L) (hlt : L < M) (ha : ∀ j, L ≤ a j) (hb : ∀ j, b j ≤ M)
    (heq : ∏ j ∈ range p, a j = ∏ j ∈ range p, b j) :
    #{j ∈ range p | a j = M} ≤ #{j ∈ range p | b j ≠ L} := by
  apply (pow_le_pow_iff_right₀ ((one_lt_div₀ hL).mpr hlt)).mp
  calc
    (M / L) ^ #{j ∈ range p | a j = M}
        = ∏ j ∈ range p, if a j = M then M / L else 1 := by
          rw [← prod_filter, prod_const]
    _ ≤ ∏ j ∈ range p, a j / L := by
          apply prod_le_prod
          intro j _
          split
          · rename_i he
            rw [he]
          · exact (one_le_div₀ hL).mpr (ha j)
    _ = ∏ j ∈ range p, b j / L := by rw [prod_div_distrib, prod_div_distrib, heq]
    _ ≤ ∏ j ∈ range p, if b j ≠ L then M / L else 1 := by
          apply prod_le_prod
          intro j _
          split
          · exact div_le_div_of_nonneg_right (hb j) hL.le
          · rename_i he
            rw [not_ne_iff.mp he, div_self hL.ne']
    _ = (M / L) ^ #{j ∈ range p | b j ≠ L} := by
          rw [← prod_filter, prod_const]

/-- A single capacity `m` bounds the counts of maxima in *every* residue
class, while `p - m` bounds all counts of minima. The rows are indexed by
residue modulo `d` and each has length `p`. -/
theorem extrema {d p : ℕ} (f : ZMod (d * p) → Γ) (hf : ∀ i, f i ≠ 0)
    (L M : Γ) (hlt : L < M) (hmin : ∀ i, L ≤ f i) (hmax : ∀ i, f i ≤ M)
    (hprod : ∀ r < d, ∏ j ∈ range p, f (↑(r + j * d)) = 1) :
    ∃ m ≤ p,
      (∀ r < d, #{j ∈ range p | f (↑(r + j * d)) = M} ≤ m) ∧
      (∀ r < d, #{j ∈ range p | f (↑(r + j * d)) = L} ≤ p - m) := by
  let row (r j : ℕ) := f (↑(r + j * d))
  let count (r : ℕ) := #{j ∈ range p | row r j = M}
  let m := (range d).sup count
  have hm : m ≤ p := by
    apply Finset.sup_le
    intro r _
    exact (card_filter_le _ _).trans_eq (card_range p)
  refine ⟨m, hm, fun r hr => Finset.le_sup (f := count) (mem_range.mpr hr), ?_⟩
  intro s hs
  by_cases hL : L = 0
  · simp [hL, hf]
  have hle : m ≤ #{j ∈ range p | ¬row s j = L} := by
    apply Finset.sup_le
    intro r hr
    exact compare_rows (row r) (row s) (pos_iff_ne_zero.mpr hL) hlt (fun _ => hmin _) (fun _ => hmax _)
      ((hprod r (mem_range.mp hr)).trans (hprod s hs).symm)
  have hsum := card_filter_add_card_filter_not (s := range p) (fun j => row s j = L)
  rw [card_range] at hsum
  change #{j ∈ range p | row s j = L} ≤ p - m
  omega

end A36.PrimePower
