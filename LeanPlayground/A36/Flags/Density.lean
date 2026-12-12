module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Global density from odd progressions

Summing a uniform restriction over all translates counts each point
exactly once for each index of the progression. Odd length gives one
unit of slack in each local inequality.
-/

@[expose] public section

namespace A36.Flags

open Finset

/-- A set meeting each translate of an odd progression in at most half
its indices has density at most `(p-1)/(2*p)`. -/
theorem density {n p : ℕ} [NeZero n] [NeZero p] (hp : Odd p) (S : Finset (ZMod n))
    (b : ZMod n) (h : ∀ a : ZMod n, 2 * #{j : ZMod p | a + b * (j.val : ZMod n) ∈ S} ≤ p) :
    2 * p * S.card ≤ (p - 1) * n := by
  let c (a : ZMod n) (j : ZMod p) := if a + b * (j.val : ZMod n) ∈ S then 1 else 0
  have ht (j : ZMod p) : ∑ a, c a j = S.card := by
    have hsum := Fintype.sum_equiv (Equiv.addRight (b * (j.val : ZMod n)))
      (fun a => c a j) (fun a => if a ∈ S then 1 else 0) (fun _ => rfl)
    rw [hsum, ← card_filter, filter_mem_eq_inter, univ_inter]
  have hs (a : ZMod n) : 2 * ∑ j, c a j ≤ p - 1 := by
    have h' := h a
    rw [card_filter] at h'
    obtain ⟨r, hr⟩ := hp
    unfold c
    omega
  have hsum := sum_le_sum (s := univ) (fun a _ => hs a)
  rw [← mul_sum, sum_comm] at hsum
  simpa only [ht, sum_const, card_univ, ZMod.card, smul_eq_mul, ← mul_assoc,
    mul_comm n (p - 1)] using hsum

end A36.Flags
