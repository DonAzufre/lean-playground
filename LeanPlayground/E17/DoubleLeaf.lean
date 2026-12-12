module

public import LeanPlayground.E17.DoubleMixed
public import LeanPlayground.E17.DoubleTrace
public import LeanPlayground.E17.ProductLeaf
public import LeanPlayground.E17.ZeroTest

/-!
# A bound for every perfect two-copy branch

The off-target probability of an exact Bell output vanishes. A nonzero
opposite row of Bob's map then forces Alice's row matrix to have rank at
most two. The two negative partial swaps in the diagonal expansion can
therefore absorb the contribution of the full swap.
-/

@[expose] public noncomputable section
namespace E17.Double
open Matrix
open scoped ComplexOrder

variable {d : ℕ}

private theorem row_energy (A : Matrix (Fin 2) (word d 2) ℂ) (i : Fin 2) :
    hs2 (row A i) = ∑ x, ‖A i x‖^2 := by
  change hs2 (row A i) = ∑ x : Fin d × Fin d × Unit, ‖A i x‖^2
  rw [hs2, Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq, row, Matrix.of_apply, Fintype.sum_prod_type,
    Fintype.sum_unique]
  rfl

private theorem missing (A B : Matrix (Fin 2) (word d 2) ℂ) (j : Fin 2)
    (hz : row B j = 0) :
    act A B (copies d 2) (j,j) (j,j) = 0 := by
  have hh (z : word d 2) : B j z = 0 := by
    exact congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M z.1 z.2.1) hz
  simp only [act, Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    hh, mul_zero, zero_mul, Finset.sum_const_zero]

theorem leaf (hd : 2 ≤ d) (A B : Matrix (Fin 2) (word d 2) ℂ)
    (he : (act A B (copies d 2)).trace.re * 2 = overlap (act A B (copies d 2))) :
    volume d 2 * overlap (act A B (copies d 2)) ≤ hs2 A * hs2 B := by
  have hp : (act A B (copies d 2)).PosSemidef :=
    (copies_state hd 2).1.mul_mul_conjTranspose_same _
  obtain ⟨t,h⟩ := bell_factor hp he
  refine ProductRows.from_diagonal hp A B (by unfold volume; exact sq_nonneg _) fun i => ?_
  let j := 1-i
  have hij : i ≠ j := (show ∀ i : Fin 2, i ≠ 1-i by decide) i
  by_cases hz : row B j = 0
  · have ht : t = 0 := by simpa only [h, ↓reduceIte, and_self] using missing A B j hz
    simp only [h, ht, ↓reduceIte, and_self, Complex.zero_re, mul_zero]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hm := mixed_zero hd A B i j (by simp [h,hij])
  have hr := rank_two hz hm
  rw [entry hd A B i i, ← row_energy, ← row_energy]
  linarith only [cancel (row A i) (row B i) hr]

end E17.Double
