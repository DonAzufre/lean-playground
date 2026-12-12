module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Choosing an order by cyclic averaging

Rotate any enumeration of the observations. In the sum over the rotations,
each observation occurs exactly once in every position. A minimizing rotation
therefore pays at most the average cost.
-/

@[expose] public section

namespace A36.Rows

open Finset

private theorem indexed_sum {ι : Type} {n : ℕ} (f : ι → ℝ) (b : ℕ → ℝ) (e : Fin n → ι) :
    ((List.ofFn e).mapIdx (fun j i => f i * b j)).sum = ∑ j, f (e j) * b j.val := by
  have he : (List.ofFn e).mapIdx (fun j i => f i * b j) =
      List.ofFn (fun j => f (e j) * b j.val) := by
    apply List.ext_getElem
    · simp
    · intro i h h'
      simp only [List.getElem_mapIdx, List.getElem_ofFn]
  rw [he, List.sum_ofFn]

/-- Some ordering of the observations costs at most the average over
cyclic rotations. No sign or monotonicity conditions are necessary. -/
theorem order {ι : Type} [Fintype ι] (f : ι → ℝ) (b : ℕ → ℝ) :
    ∃ I : List ι, I.Nodup ∧ (∀ i, i ∈ I) ∧ I.length = Fintype.card ι ∧
      (Fintype.card ι : ℝ) * (I.mapIdx (fun j i => f i * b j)).sum ≤
        (∑ i, f i) * (∑ j ∈ range (Fintype.card ι), b j) := by
  by_cases h : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h
    exact ⟨[], List.nodup_nil, fun i => isEmptyElim i, h.symm, by simp⟩
  let n := Fintype.card ι
  have : NeZero n := ⟨h⟩
  let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
  let C (i : Fin n) := ∑ j : Fin n, f (e (i+j)) * b j.val
  have hsum : ∑ i, C i = (∑ i, f i) * ∑ j ∈ range n, b j := by
    unfold C
    rw [sum_comm, ← Fin.sum_univ_eq_sum_range, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_mul]
    exact congrArg (· * b j.val) (((Equiv.addRight j).trans e).sum_comp f)
  obtain ⟨i,_,hi⟩ := univ.exists_min_image C univ_nonempty
  let u := (Equiv.addLeft i).trans e
  refine ⟨List.ofFn u, List.nodup_ofFn.mpr u.injective,
    fun j => List.mem_ofFn.mpr (u.surjective j), List.length_ofFn, ?_⟩
  rw [indexed_sum, ← hsum]
  have hle := sum_le_sum hi
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  exact hle

end A36.Rows
