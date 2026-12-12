module

public import LeanPlayground.A36.Tangent.Path
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Folding the alternating edge sum on an odd cycle

Reflection reverses the orientation of every paired edge. The two
contributions therefore have opposite signs, while the edge fixed by
reflection contributes zero. An even vector is determined by its values
on the resulting path.
-/

@[expose] public noncomputable section

namespace A36.Tangent

open Finset

variable {n : ℕ} [NeZero n]

/-- Every vertex is represented by a vertex of the path or its reflection. -/
theorem half_repr (hn : Odd n) (i : ZMod n) :
    ∃ j < n / 2 + 1, i = (j : ZMod n) ∨ i = -(j : ZMod n) := by
  by_cases hi : i.val ≤ n / 2
  · exact ⟨i.val, Nat.lt_succ_of_le hi, Or.inl (ZMod.natCast_zmod_val _).symm⟩
  have h := Nat.odd_iff.mp hn
  refine ⟨n - i.val, by omega, Or.inr ?_⟩
  rw [Nat.cast_sub i.val_lt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub, neg_neg]

/-- Restriction to the folded path is injective on even functions. -/
theorem even_zero (hn : Odd n) (u : ZMod n → ℂ) (hu : ∀ i, u (-i) = u i)
    (h : ∀ j < n / 2 + 1, u (j : ZMod n) = 0) : u = 0 := by
  funext i
  obtain ⟨j, hj, rfl | rfl⟩ := half_repr hn i
  · exact h j hj
  · exact (hu _).trans (h j hj)

/-- The coefficient on a folded edge is the difference of its directed ratios. -/
def coeff (z : ZMod n → ℂ) (i : ℕ) : ℂ :=
  z ↑(i + 1 : ℕ) / z ↑i - z ↑i / z ↑(i + 1 : ℕ)

private theorem sum_edges (hn : Odd n) (f : ZMod n → ℂ) :
    ∑ i, f i = (∑ i ∈ range (n / 2), (f ↑i + f (-((i : ZMod n) + 1)))) + f ↑(n / 2) := by
  let m := n / 2
  have hn' : n = m + (m + 1) := by
    have := Nat.odd_iff.mp hn
    unfold m
    omega
  calc
    _ = ∑ i ∈ range (m + (m + 1)), f ↑i := by
      refine sum_bij (fun i _ => i.val)
        (fun i _ => mem_range.mpr (by rw [← hn']; exact i.val_lt))
        (fun _ _ _ _ h => ZMod.val_injective _ h) ?_ (fun i _ => by rw [ZMod.natCast_zmod_val])
      intro i hi
      rw [mem_range, ← hn'] at hi
      exact ⟨↑i, mem_univ _, ZMod.val_natCast_of_lt hi⟩
    _ = _ := by
      rw [sum_range_add, ← sum_range_reflect (fun i => f ↑(m + i : ℕ)) (m + 1),
        sum_range_succ, sum_add_distrib, add_assoc]
      congr 1
      rw [Nat.add_sub_cancel, Nat.sub_self, Nat.add_zero]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      have he : m + (m - i) + (i + 1) = n := by
        have := mem_range.mp hi
        omega
      have hz : (↑(m + (m - i) : ℕ) : ZMod n) + (↑i + 1) = 0 := by
        rw [← Nat.cast_succ, ← Nat.cast_add, he, ZMod.natCast_self]
      rw [eq_neg_of_add_eq_zero_left hz]

/-- An even triple satisfying the cyclic identity gives a vanishing form on the path. -/
theorem fold (hn : Odd n) (z u v : ZMod n → ℂ)
    (hz : ∀ i, z (-i) = z i) (hu : ∀ i, u (-i) = u i) (hv : ∀ i, v (-i) = v i)
    (h : ∑ i : ZMod n, z (i + 1) / z i * (u i * v (i + 1) - u (i + 1) * v i) = 0) :
    path (n / 2 + 1) (coeff z) (fun i => u ↑i) (fun i => v ↑i) = 0 := by
  have hmid : (↑(n / 2) : ZMod n) + 1 = -↑(n / 2) := by
    apply eq_neg_of_add_eq_zero_left
    have hn' : n / 2 + 1 + n / 2 = n := by have := Nat.odd_iff.mp hn; omega
    rw [← Nat.cast_succ, ← Nat.cast_add, hn', ZMod.natCast_self]
  rw [sum_edges hn] at h
  simp only [hmid, hu, hv, sub_self, mul_zero, add_zero] at h
  unfold path
  rw [Nat.add_sub_cancel]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) h
  have hr (j : ZMod n) : -(j + 1) + 1 = -j := by
    rw [neg_add, add_assoc, neg_add_cancel, add_zero]
  simp only [coeff, Nat.cast_succ, hr, hz, hu, hv, sub_mul]
  ring

end A36.Tangent
