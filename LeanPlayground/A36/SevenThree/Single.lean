module

public import LeanPlayground.A36.SevenThree.Label
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # A single surviving mode in characteristic three

After shifting the surviving mode to zero, the vector is constant. The first
moment forces the transform of its column labels to vanish at one nonzero
frequency. Frobenius cycles through all six nonzero frequencies, so all
seven labels would coincide, contradicting the column bound.
-/

@[expose] public section

namespace A36.SevenThree

open Finset
open scoped Classical

variable {K : Type*} [Field K] {w : K}

variable [CharP K 3]

/-- An isolated frequency with more than twice the block count is impossible. -/
theorem single {d : ℕ} (hw : IsPrimitiveRoot w 7) (T : ZMod 7 → ℕ)
    (hsum : ∑ l, T l ≤ 7 * d) (x : ZMod 7 → K) (σ : ZMod 7 → ZMod 3)
    (hx : ∃ r, x r ≠ 0) (hσ : ∀ j, #{r : ZMod 7 | x r ≠ 0 ∧ σ r = j} ≤ 3)
    (h1 : ∀ l, T l ≤ d → ∑ r, (x r * (↑(σ r).val : K)) * w ^ (l.val * r.val) = 0)
    (a : ZMod 7) (ha : 2 * d < T a)
    (hkill : ∀ l, l ≠ a → ∑ r, x r * w ^ (l.val * r.val) = 0) : False := by
  classical
  let y (r : ZMod 7) := x r * chi hw (a * r)
  have hy : ∀ r s, y r = y s := by
    apply constant_of_vanishing hw
    intro l hl
    simp_rw [y, mul_assoc, ← AddChar.map_add_eq_mul, ← add_mul, chi_mul hw]
    exact hkill (a + l) (by simpa using hl)
  obtain ⟨r, hr⟩ := hx
  have hnr : y r ≠ 0 := mul_ne_zero hr (pow_ne_zero _ (hw.ne_zero (by decide)))
  obtain ⟨l, hl⟩ : ∃ l, T l ≤ d := by
    by_contra! he
    have hlt := sum_lt_sum_of_nonempty univ_nonempty (fun j _ => he j)
    exact hsum.not_gt (by simpa [ZMod.card] using hlt)
  have hla : l - a ≠ 0 := sub_ne_zero.mpr (by rintro rfl; omega)
  have hc : ∀ s, σ s = σ 0 := by
    apply labels_constant hw σ (l - a) hla
    unfold Fσ
    apply (mul_eq_zero.mp (show y r * _ = 0 from ?_)).resolve_left hnr
    rw [Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h1 l hl)
    rw [hy r i, show y i = x i * chi hw (a * i) from rfl,
      mul_mul_mul_comm, ← AddChar.map_add_eq_mul, ← add_mul, add_sub_cancel, chi_mul hw]
  have hfull : univ.filter (fun s : ZMod 7 => x s ≠ 0 ∧ σ s = σ 0) = univ := by
    ext s
    simp only [mem_filter, mem_univ, true_and, hc s, and_true, iff_true]
    exact left_ne_zero_of_mul (show y s ≠ 0 from (hy r s) ▸ hnr)
  have h := hσ (σ 0)
  rw [hfull, card_univ, ZMod.card] at h
  omega

end A36.SevenThree
