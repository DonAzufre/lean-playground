module

public import LeanPlayground.E17.Forms

/-!
# The scaled projection for blocks of antisymmetric pairs

On a single pair the antisymmetric operator is identity minus swap.
Multiplying the normalized state by its rank gives an orthogonal
projection. Tensoring preserves this identity, with one rank factor
per pair.
-/

@[expose] public noncomputable section
namespace E17

open Matrix
open scoped ComplexOrder

private theorem wedge_square (d : ℕ) : wedge d * wedge d = (2 : ℂ) • wedge d := by
  have hw : wedge d = 1 - flipOp (Fin d) := by
    ext x y
    simp [wedge, flipOp, Matrix.one_apply, Prod.ext_iff]
  have hf : flipOp (Fin d) * flipOp (Fin d) = 1 := by
    ext x y
    have h (z : Fin d × Fin d) : flipOp (Fin d) x z = if x.swap = z then 1 else 0 := by
      simp [flipOp, Prod.ext_iff, and_comm]
    rw [Matrix.mul_apply]
    simp only [h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp [flipOp, Matrix.one_apply, Prod.ext_iff, and_comm]
  rw [hw, sub_mul, one_mul, mul_sub, mul_one, hf, ← neg_sub 1 (flipOp (Fin d)),
    sub_neg_eq_add, two_smul]

/-- Rank of the antisymmetric subspace, as a real scalar. -/
def pairRank (d : ℕ) : ℝ := (d:ℝ) * (d-1) / 2

private theorem rho_square {d : ℕ} (hd : 2 ≤ d) :
    (pairRank d : ℂ) • (rho d * rho d) = rho d := by
  have h : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h' : (d : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show d ≠ 1 by omega))
  unfold rho
  rw [Matrix.smul_mul, Matrix.mul_smul, wedge_square, smul_smul, smul_smul, smul_smul]
  congr 1
  unfold pairRank
  push_cast
  field_simp

private theorem par_square {H J : Type} [Fintype H] [Fintype J]
    (R : Bi H) (S : Bi J) (a b : ℂ) :
    (a*b) • (par R S * par R S) = par (a • (R*R)) (b • (S*S)) := by
  rw [par_eq, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]
  ext i j
  simp only [Matrix.smul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    par, Matrix.of_apply, smul_eq_mul]
  change a*b * ((R*R) (i.1.1,i.2.1) (j.1.1,j.2.1) * (S*S) (i.1.2,i.2.2) (j.1.2,j.2.2)) = _
  ring

theorem copies_square {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    (pairRank d : ℂ)^n • (copies d n * copies d n) = copies d n := by
  induction n with
  | zero =>
    change (pairRank d : ℂ)^0 • (trivialPair * trivialPair) = trivialPair
    simp [trivialPair]
  | succ n ih =>
    change (pairRank d : ℂ)^(n+1) • (par (rho d) (copies d n) * par (rho d) (copies d n)) =
      par (rho d) (copies d n)
    rw [pow_succ', par_square, rho_square hd, ih]

theorem copies_square_three (n : ℕ) :
    (3 : ℂ)^n • (copies 3 n * copies 3 n) = copies 3 n := by
  simpa only [show pairRank 3 = 3 by norm_num [pairRank], Complex.ofReal_ofNat] using
    copies_square (by decide : 2 ≤ 3) n

private theorem hs_trace {H : Type} [Fintype H] (A B : Matrix H H ℂ) :
    (Aᴴ * B).trace = star (fun i : H × H => A i.1 i.2) ⬝ᵥ (fun i => B i.1 i.2) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    dotProduct, Fintype.sum_prod_type, Pi.star_apply]
  exact Finset.sum_comm

/-- The Hilbert-Schmidt norm of the image is controlled exactly by
the quadratic form of the input state. -/
theorem hs2_apply_copies_rank {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (Z : Matrix (word d n) (word d n) ℂ) :
    (pairRank d)^n * hs2 (applyOp (copies d n) Z) = form (copies d n) Z := by
  let R := copies d n
  let v : word d n × word d n → ℂ := fun i => Z i.1 i.2
  have hh : Rᴴ = R := (copies_state hd n).1.isHermitian.eq
  have he : (pairRank d : ℂ)^n • (star (R *ᵥ v) ⬝ᵥ (R *ᵥ v)) = star v ⬝ᵥ (R *ᵥ v) := by
    rw [Matrix.star_mulVec, hh, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      ← dotProduct_smul, ← Matrix.smul_mulVec, copies_square hd]
  rw [hs2, form, hs_trace, hs_trace]
  change (pairRank d)^n * (star (R *ᵥ v) ⬝ᵥ (R *ᵥ v)).re = (star v ⬝ᵥ (R *ᵥ v)).re
  rw [← he, ← Complex.ofReal_pow,
    smul_eq_mul, Complex.re_ofReal_mul]

theorem hs2_apply_copies (n : ℕ) (Z : Matrix (word 3 n) (word 3 n) ℂ) :
    (3 : ℝ)^n * hs2 (applyOp (copies 3 n) Z) = form (copies 3 n) Z := by
  simpa only [show pairRank 3 = 3 by norm_num [pairRank]] using
    hs2_apply_copies_rank (by decide : 2 ≤ 3) n Z

theorem trace_identity_word_dim (d n : ℕ) :
    ((1 : Bi (word d n)).trace).re = ((d : ℝ)^n)^2 := by
  rw [Matrix.trace_one, Complex.natCast_re, Fintype.card_prod, word_card,
    Nat.cast_mul, Nat.cast_pow, sq]

theorem trace_identity_word (n : ℕ) :
    ((1 : Bi (word 3 n)).trace).re = ((3 : ℝ)^n)^2 := by
  simpa only [Nat.cast_ofNat] using trace_identity_word_dim 3 n

end E17
