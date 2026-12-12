module

public import LeanPlayground.E17.MergeWalsh

/-!
# XOR-covariant amplitudes on the binary cube

With the side information fixed, x indexes the two possible input letters
at each site, and y indexes the two choices of letter to discard. A site
is kept when the bits differ. The common factor in the amplitude matrix
represents the uniform input. The squared Walsh coefficients diagonalise
its Gram matrix, and the expected number of kept sites is the gross score.
-/

@[expose] public noncomputable section
namespace E17.Merge

open Matrix

variable {n : ℕ}

def xor (x y : Bits n) : Bits n := fun i => Bool.xor (x i) (y i)

private theorem cancel (x y : Bits n) : xor x (xor x y) = y := by
  funext i
  simp [xor]

private def translate (x : Bits n) : Bits n ≃ Bits n :=
  ⟨xor x, xor x, cancel x, cancel x⟩

/-- Joint amplitude matrix for uniform x and an XOR-covariant signal. -/
def xorMatrix (F : Bits n → ℝ) : Matrix (Bits n) (Bits n) ℝ :=
  Matrix.of fun x y => F (xor x y) / Real.sqrt (Fintype.card (Bits n) : ℝ)

private theorem symmetric (F : Bits n → ℝ) : (xorMatrix F)ᵀ = xorMatrix F := by
  ext x y
  have h : xor y x = xor x y := funext fun i => Bool.xor_comm _ _
  simp only [Matrix.transpose_apply, xorMatrix, Matrix.of_apply, h]

private theorem character (w x y : Bits n) :
    walshSign w (xor x y) = walshSign w x * walshSign w y := by
  rw [walshSign, walshSign, walshSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases w i <;> cases hx : x i <;> cases hy : y i <;> simp [xor, hx, hy, Weak.sgn]

private theorem sign_comm (x w : Bits n) : walshSign x w = walshSign w x := by
  rw [walshSign, walshSign]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases x i <;> cases w i <;> simp [Weak.sgn]

/-- The columns of the Walsh transform are eigenvectors of the joint
amplitude matrix with eigenvalues given by the transform of F. -/
theorem xor_eigenvectors (F : Bits n → ℝ) :
    xorMatrix F * walshMatrix n = walshMatrix n * diagonal (walsh F) := by
  ext x w
  rw [Matrix.mul_apply, Matrix.mul_diagonal, ← (translate x).sum_comp]
  simp only [walshMatrix, Matrix.of_apply, walsh, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  change F (xor x (xor x y)) / _ * (walshSign (xor x y) w / _) = _
  rw [cancel, sign_comm (xor x y), character, sign_comm x w]
  ring

/-- The normalized conditional Gram matrix has exactly the squared
Walsh coefficients on its diagonal in the orthonormal Walsh basis. -/
theorem xor_gram (F : Bits n → ℝ) :
    (walshMatrix n)ᵀ * ((xorMatrix F)ᵀ * xorMatrix F) * walshMatrix n =
      diagonal (spectrum F) := by
  rw [symmetric, Matrix.mul_assoc, Matrix.mul_assoc, xor_eigenvectors,
    ← Matrix.mul_assoc (xorMatrix F), xor_eigenvectors,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, walsh_orthogonal, Matrix.one_mul,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext w
  exact (sq _).symm

/-- The law of the XOR mask is the squared signal. -/
theorem xor_law (F g : Bits n → ℝ) :
    ∑ x, ∑ y, (xorMatrix F x y)^2 * g (xor x y) = ∑ u, (F u)^2 * g u := by
  have h : 0 < (Fintype.card (Bits n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have he (x : Bits n) : ∑ y, (xorMatrix F x y)^2 * g (xor x y) =
      (Fintype.card (Bits n) : ℝ)⁻¹ * ∑ u, (F u)^2 * g u := by
    rw [← (translate x).sum_comp (fun u => (F u)^2 * g u), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    change (F (xor x y) / _)^2 * g (xor x y) = _ * ((F (xor x y))^2 * g (xor x y))
    rw [div_pow, Real.sq_sqrt h.le]
    ring
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_inv_cancel_left₀ h.ne']

theorem xor_mass (F : Bits n → ℝ) (hF : energy F = 1) :
    ∑ x, ∑ y, (xorMatrix F x y)^2 = 1 := by
  rw [← hF, energy]
  simpa only [mul_one] using xor_law F (fun _ => 1)

/-- Each site contributes one unit precisely when the two bits differ. -/
theorem xor_gross (F : Bits n → ℝ) :
    ∑ i : Fin n, ∑ x : Bits n, ∑ y : Bits n,
      (if x i = y i then 0 else (xorMatrix F x y)^2) = gross F := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := xor_law F (fun u => if u i then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  cases hx : x i <;> cases hy : y i <;> simp [xor, hx, hy]

end E17.Merge
