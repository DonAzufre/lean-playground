module

public import LeanPlayground.A36.SevenThree.Core
import Mathlib.Algebra.GroupWithZero.Units.Equiv

/-! # Locating the two high modes on seven rows

Reflection pairs the nonzero frequencies. Once one such pair lies
above twice the block count, at least one more pair must lie above
the block count. The budget then excludes the zero mode and a third pair.
-/

@[expose] public section

namespace A36.SevenThree

open Finset
open scoped Classical

private theorem sum_pairs (T : ZMod 7 → ℕ) (hsym : ∀ l, T (-l) = T l)
    (a : ZMod 7) (ha : a ≠ 0) :
    ∑ l, T l = T 0 + 2 * (T a + T (2 * a) + T (3 * a)) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [← Equiv.sum_comp (Equiv.mulRight₀ a ha) T,
    show (univ : Finset (ZMod 7)) = {0, 1, -1, 2, -2, 3, -3} by decide,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  change T (0 * a) + (T (1 * a) + (T (-1 * a) + (T (2 * a) + (T (-2 * a) +
    (T (3 * a) + T (-3 * a)))))) = _
  simp only [zero_mul, neg_mul, one_mul, hsym]
  omega

/-- On a nonempty ternary block the only two high modes form an opposite
pair, and at least one of the other two pairs is also absent from the
first moment. -/
theorem mode {K : Type*} [Field K] [CharP K 3] {w : K} {d : ℕ}
    (hw : IsPrimitiveRoot w 7) (T : ZMod 7 → ℕ)
    (hsym : ∀ l, T (-l) = T l) (hsum : ∑ l, T l ≤ 7 * d)
    (x : ZMod 7 → K) (σ : ZMod 7 → ZMod 3)
    (hx : ∃ r, x r ≠ 0) (hσ : ∀ j, #{r : ZMod 7 | x r ≠ 0 ∧ σ r = j} ≤ 3)
    (h0 : ∀ l, T l ≤ 2 * d → ∑ r, x r * w ^ (l.val * r.val) = 0)
    (h1 : ∀ l, T l ≤ d → ∑ r, (x r * (↑(σ r).val : K)) * w ^ (l.val * r.val) = 0) :
    ∃ a : ZMod 7, a ≠ 0 ∧ 2 * d < T a ∧ (∀ l, l ≠ a → l ≠ -a → T l ≤ 2 * d) ∧
      T 0 ≤ d ∧ (T (2 * a) ≤ d ∨ T (3 * a) ≤ d) := by
  obtain ⟨u, v, huv, hu, hv, hlarge⟩ := survivors hw T hsum x σ hx hσ h0 h1
  obtain ⟨a, ha, hhigh⟩ : ∃ a, a ≠ 0 ∧ 2 * d < T a := by
    by_cases h : u = 0
    · exact ⟨v, h ▸ huv.symm, hv⟩
    exact ⟨u, h, hu⟩
  have cases7 : ∀ a l : ZMod 7, a ≠ 0 → l = 0 ∨ l = a ∨ l = -a ∨ l = 2*a ∨
      l = -(2*a) ∨ l = 3*a ∨ l = -(3*a) := by decide
  have hpair : d < T (2 * a) ∨ d < T (3 * a) := by
    by_contra! h
    have hsub : ({l | d < T l} : Finset (ZMod 7)) ⊆ ({0, a, -a} : Finset (ZMod 7)) := by
      intro l hl
      have hd := (mem_filter.mp hl).2
      rcases cases7 a l ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · simp
      · simp
      · omega
      · rw [hsym] at hd; omega
      · omega
      · rw [hsym] at hd; omega
    have hle : #({0, a, -a} : Finset (ZMod 7)) ≤ 3 :=
      card_le_three
    exact (by decide : ¬ 4 ≤ 3) (hlarge.trans ((card_le_card hsub).trans hle))
  rw [sum_pairs T hsym a ha] at hsum
  refine ⟨a, ha, hhigh, ?_, by omega, by omega⟩
  intro l hl hl'
  rcases cases7 a l ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · contradiction
  · contradiction
  · omega
  · rw [hsym]; omega
  · omega
  · rw [hsym]; omega

end A36.SevenThree
