module

public import LeanPlayground.E17.MergeBits

/-!
# Coordinate steering and the Walsh spectrum

For a real unit vector on the binary cube, flipping one frequency
corresponds to multiplying the input by the sign of one bit. Thus the
bias of each retained coordinate is bounded by the affinity between
the spectral distribution and its translate along that coordinate.
-/
@[expose] public noncomputable section
namespace E17.Merge
open Matrix

variable {n : ℕ}

def walshSign (w x : Bits n) : ℝ :=
  ∏ i : Fin n, if w i then Weak.sgn (x i) else 1

private theorem sign_flip (i : Fin n) (w x : Bits n) :
    walshSign (flip i w) x = walshSign w x * Weak.sgn (x i) := by
  unfold walshSign
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => if w j then Weak.sgn (x j) else 1)
        (Finset.mem_univ i)]
  have h : (∏ j ∈ Finset.univ.erase i, if flip i w j then Weak.sgn (x j) else 1) =
      ∏ j ∈ Finset.univ.erase i, if w j then Weak.sgn (x j) else 1 := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [flip, Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [h, mul_right_comm _ _ (Weak.sgn (x i))]
  congr 1
  cases hw : w i <;> simp [flip, hw]

private theorem sign_orthogonal (x y : Bits n) :
    (∑ w, walshSign w x * walshSign w y) =
      if x = y then (Fintype.card (Bits n) : ℝ) else 0 := by
  split
  · subst y
    have sq (w : Bits n) : walshSign w x * walshSign w x = 1 := by
      rw [walshSign, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ => ?_
      split <;> simp
    simp [sq]
  · rename_i hxy
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      exact hxy (funext h)
    have hs : Weak.sgn (x i) * Weak.sgn (y i) = -1 := by
      cases hx : x i <;> cases hy : y i <;> simp_all [Weak.sgn]
    let e := Function.Involutive.toPerm (flip i) (flip_flip i)
    have he := Equiv.sum_comp e (fun w => walshSign w x * walshSign w y)
    have hh (w : Bits n) : walshSign (e w) x * walshSign (e w) y =
        -(walshSign w x * walshSign w y) := by
      change walshSign (flip i w) x * walshSign (flip i w) y = _
      rw [sign_flip, sign_flip, mul_mul_mul_comm, hs, mul_neg_one]
    simp only [hh, Finset.sum_neg_distrib] at he
    linarith

/-- Real orthonormal Walsh matrix with frequencies as rows. -/
def walshMatrix (n : ℕ) : Matrix (Bits n) (Bits n) ℝ :=
  Matrix.of fun w x => walshSign w x / Real.sqrt (Fintype.card (Bits n) : ℝ)

theorem walsh_orthogonal (n : ℕ) : (walshMatrix n)ᵀ * walshMatrix n = 1 := by
  have h : (0 : ℝ) < Fintype.card (Bits n) := Nat.cast_pos.mpr Fintype.card_pos
  ext x y
  simp only [Matrix.mul_apply, Matrix.transpose_apply, walshMatrix, Matrix.of_apply,
    div_mul_div_comm, Real.mul_self_sqrt h.le]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, sign_orthogonal,
    Matrix.one_apply]
  split
  · exact mul_inv_cancel₀ h.ne'
  · exact zero_mul _

def walsh (F : Bits n → ℝ) : Bits n → ℝ := walshMatrix n *ᵥ F

theorem walsh_parseval (F G : Bits n → ℝ) :
    (∑ w, walsh F w * walsh G w) = ∑ x, F x * G x := by
  change (walshMatrix n *ᵥ F) ⬝ᵥ (walshMatrix n *ᵥ G) = F ⬝ᵥ G
  rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, walsh_orthogonal,
    Matrix.one_mulVec, dotProduct_comm]

def spectrum (F : Bits n → ℝ) (w : Bits n) : ℝ := walsh F w ^ 2

theorem spectrum_nonneg (F : Bits n → ℝ) (w : Bits n) : 0 ≤ spectrum F w :=
  sq_nonneg _

theorem spectrum_mass (F : Bits n → ℝ) : ∑ w, spectrum F w = energy F := by
  simp only [spectrum, energy, sq, walsh_parseval]

private theorem walsh_shift (i : Fin n) (F : Bits n → ℝ) (w : Bits n) :
    walsh (fun x => Weak.sgn (x i) * F x) w = walsh F (flip i w) := by
  simp only [walsh, walshMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, sign_flip]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

private theorem bit_affinity (F : Bits n → ℝ) (hF : energy F = 1) (i : Fin n) :
    (∑ x : Bits n, if x i then (F x)^2 else 0) ≤
      1/2 + (1/2)*∑ x, Real.sqrt (spectrum F x * spectrum F (flip i x)) := by
  have he : 2 * (∑ x : Bits n, if x i then (F x)^2 else 0) =
      energy F - ∑ x, F x * (Weak.sgn (x i) * F x) := by
    rw [energy, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases x i <;> simp [Weak.sgn] <;> ring
  rw [hF, ← walsh_parseval F (fun x => Weak.sgn (x i) * F x)] at he
  simp only [walsh_shift] at he
  have hab : -(∑ w, walsh F w * walsh F (flip i w)) ≤
      ∑ w, Real.sqrt (spectrum F w * spectrum F (flip i w)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun x _ => Real.le_sqrt_of_sq_le ?_
    simp only [spectrum, neg_sq, mul_pow, le_refl]
  linarith only [hab, he]

theorem walsh_bound (F : Bits n → ℝ) (hF : energy F = 1) :
    (∑ x, spectrum F x = 1) ∧ gross F ≤ (n : ℝ)/2 +
      (1/2) * ∑ i : Fin n, ∑ x, Real.sqrt (spectrum F x * spectrum F (flip i x)) := by
  refine ⟨(spectrum_mass F).trans hF, ?_⟩
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => bit_affinity F hF i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at h
  unfold gross
  convert h using 1
  ring

end E17.Merge
