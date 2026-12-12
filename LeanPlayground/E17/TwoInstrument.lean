module

public import LeanPlayground.E17.TwoBasic

/-!
# The initial filters and the local readout labels for two qutrit pairs

Repeated words occur in two of Bob's outcomes, each with squared
amplitude one half. Each off-diagonal word occurs once.
-/

@[expose] public noncomputable section
namespace E17.Two
open Matrix

theorem energy : hs2 A = 6 := by
  rw [hs2, A, diagonal_conjTranspose, diagonal_mul_diagonal, trace_diagonal]
  change (∑ z : Fin 3 × Fin 3 × Unit, star (if z.1 = z.2.1 then (0:ℂ) else 1) *
    (if z.1 = z.2.1 then 0 else 1)).re = 6
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_three]

theorem complete : Complete B := by
  have h : (Real.sqrt (1/2) : ℂ) * (Real.sqrt (1/2) : ℂ) = 1/2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hm (j : Fin 3) (z : H) : star (b j z) * b j z =
      if z.1 = j ∨ z.2.1 = j then 0 else if z.1 = z.2.1 then 1/2 else 1 := by
    unfold b
    split
    · simp
    split
    · rw [Complex.star_def, Complex.conj_ofReal, h]
    · simp
  simp only [Complete, B, diagonal_conjTranspose, diagonal_mul_diagonal]
  ext z w
  by_cases he : z = w
  · subst w
    simp only [Matrix.sum_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, hm,
      Fin.sum_univ_three]
    rcases z with ⟨i,j,⟨⟩⟩
    fin_cases i <;> fin_cases j <;> norm_num
  · simp [Matrix.sum_apply, Matrix.diagonal_apply_ne _ he, Matrix.one_apply_ne he]

theorem x_inj (j : Fin 3) : Function.Injective (fun z : Fin 3 × Fin 2 => x j z.1 z.2) := by
  unfold Function.Injective
  revert j
  decide

theorem y_inj (j i : Fin 3) : Function.Injective (fun z : Fin 2 × Fin 2 => y j i z.1 z.2) := by
  unfold Function.Injective
  revert j i
  decide

theorem phases (i : Fin 3) (t : Fin 2) : star (a i t) * a i t = 1 := by
  unfold a
  split <;> simp

end E17.Two
