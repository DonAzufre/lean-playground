module

public import LeanPlayground.E17.ProductDiagonal
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Bounding a leaf from its diagonal entries

Positivity of the output controls all real off-diagonal entries by
the geometric means of the diagonal ones. Summing against the Bell
vector and applying Cauchy–Schwarz then costs the product of the two
Hilbert–Schmidt energies, with no dependence on the output dimension.
-/

@[expose] public noncomputable section
namespace E17.ProductRows
open Matrix
open scoped ComplexOrder

variable {H O : Type} [Fintype H] [Fintype O]

private theorem entry_sq {R : Matrix H H ℂ} (hp : R.PosSemidef) (i j : H) :
    (R i j).re^2 ≤ (R i i).re * (R j j).re := by
  classical
  have he : (R j i).re = (R i j).re := by
    rw [← hp.isHermitian.apply j i, Complex.star_def, Complex.conj_re]
  have hq (x : ℝ) : 0 ≤ (R i i).re * (x*x) + (2 * (R i j).re) * x + (R j j).re := by
    have h := (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg
      (Pi.single i (x:ℂ) + Pi.single j 1))).1
    simp only [star_add, Pi.star_single, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
      single_dotProduct, Matrix.mulVec, dotProduct_single, star_one, mul_one, one_mul,
      Complex.star_def, Complex.conj_ofReal, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, he] at h
    linarith only [h]
  have h := discrim_le_zero hq
  unfold discrim at h
  linarith only [h]

private def rowLen (A : Matrix O H ℂ) (i : O) : ℝ := Real.sqrt (∑ x, ‖A i x‖^2)

private theorem hs2_rows (A : Matrix O H ℂ) : hs2 A = ∑ i, rowLen A i ^ 2 := by
  rw [hs2, Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]
  exact Finset.sum_congr rfl fun i _ =>
    (Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg ‖A i x‖)).symm

private theorem from_diagonal {R : Bi O} (hp : R.PosSemidef)
    (A B : Matrix O H ℂ) {v : ℝ} (hv : 0 ≤ v)
    (hdiag : ∀ i, v * (R (i,i) (i,i)).re ≤
      (∑ x, ‖A i x‖^2) * (∑ x, ‖B i x‖^2)) :
    v * overlap R ≤ hs2 A * hs2 B := by
  have hn (i : O) : 0 ≤ v * (R (i,i) (i,i)).re :=
    mul_nonneg hv (Complex.nonneg_iff.mp hp.diag_nonneg).1
  have he (i : O) : Real.sqrt (v * (R (i,i) (i,i)).re) ≤ rowLen A i * rowLen B i := by
    rw [rowLen, rowLen, ← Real.sqrt_mul (Finset.sum_nonneg fun x _ => sq_nonneg _)]
    exact Real.sqrt_le_sqrt (hdiag i)
  rw [hs2_rows, hs2_rows]
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (rowLen A) (rowLen B))
  rw [overlap, sq, Finset.sum_mul]
  simp only [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  refine le_trans ?_ (mul_le_mul (he i) (he j) (Real.sqrt_nonneg _) (by unfold rowLen; positivity))
  rw [← Real.sqrt_mul (hn i)]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, mul_mul_mul_comm v _ v, ← sq]
  exact mul_le_mul_of_nonneg_left (entry_sq hp _ _) (sq_nonneg _)

/-- Only Alice's rows factor over the input copies. -/
theorem leaf {d n : ℕ} {O : Type} [Fintype O] (hd : 2 ≤ d)
    (A B : Matrix O (word d n) ℂ) (ha : ∀ i, Factor n (A i)) :
    volume d n * overlap (act A B (copies d n)) ≤ hs2 A * hs2 B := by
  have hp : (act A B (copies d n)).PosSemidef :=
    (copies_state hd n).1.mul_mul_conjTranspose_same (Matrix.kronecker A B)
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hv : 0 ≤ volume d n := pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) _
  refine from_diagonal hp A B hv fun i => ?_
  have he : act A B (copies d n) (i,i) (i,i) =
      ∑ x : word d n × word d n, ∑ y : word d n × word d n,
        (A i x.1 * B i x.2) * copies d n x y * star (A i y.1 * B i y.2) := by
    simp only [act, Matrix.kronecker, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [he]
  exact diagonal hd (ha i)

end E17.ProductRows
