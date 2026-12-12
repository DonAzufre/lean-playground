module

public import LeanPlayground.E17.Forms
public import LeanPlayground.E17.Sparse

/-! # Diagonal elements of a product filter on two antisymmetric copies -/
@[expose] public noncomputable section
namespace E17.Double
open Matrix

def row {d : ℕ} (A : Matrix (Fin 2) (word d 2) ℂ) (i : Fin 2) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b => A i (a,b,())

variable {d : ℕ}
open scoped ComplexOrder

private theorem delta (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (1:ℂ) else 0) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
  split_ifs <;> simp_all

private theorem expansion (hd : 2 ≤ d) (a b c e : Fin d) (z : (Fin d × Fin d × Unit) × (Fin d × Fin d × Unit)) :
    (volume d 2 : ℂ) * copies d 2 ((a,b,()),(c,e,())) z =
      (if ((a,b,()),(c,e,())) = z then 1 else 0) -
      (if ((c,b,()),(a,e,())) = z then 1 else 0) -
      (if ((a,e,()),(c,b,())) = z then 1 else 0) +
      (if ((c,e,()),(a,b,())) = z then 1 else 0) := by
  have h : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h' : (d : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show d ≠ 1 by omega))
  change (volume d 2 : ℂ) * (rho d (a,c) (z.1.1,z.2.1) *
    (rho d (b,e) (z.1.2.1,z.2.2.1) * trivialPair ((),()) ((),()))) = _
  simp only [volume, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_natCast, Complex.ofReal_one, rho, Matrix.smul_apply, smul_eq_mul,
    trivialPair, Matrix.one_apply_eq, mul_one]
  rw [sq, mul_mul_mul_comm, mul_inv_cancel_left₀ (mul_ne_zero h h'),
    mul_inv_cancel_left₀ (mul_ne_zero h h')]
  rw [wedge, Matrix.of_apply, Matrix.of_apply, mul_sub, sub_mul, sub_mul]
  simp only [delta, Prod.ext_iff, Subsingleton.elim z.1.2.2 (), Subsingleton.elim z.2.2.2 (),
    true_and, and_assoc, and_comm, and_left_comm]
  ring

private theorem contraction (hd : 2 ≤ d) (a b c e : Fin d)
    (f : (Fin d × Fin d × Unit) × (Fin d × Fin d × Unit) → ℂ) :
    (volume d 2 : ℂ) * (∑ z, copies d 2 ((a,b,()),(c,e,())) z * f z) =
      f ((a,b,()),(c,e,())) - f ((c,b,()),(a,e,())) -
      f ((a,e,()),(c,b,())) + f ((c,e,()),(a,b,())) := by
  rw [Finset.mul_sum]
  trans ∑ z, (((if ((a,b,()),(c,e,())) = z then 1 else 0) -
      (if ((c,b,()),(a,e,())) = z then 1 else 0) -
      (if ((a,e,()),(c,b,())) = z then 1 else 0) +
      (if ((c,e,()),(a,b,())) = z then 1 else 0)) : ℂ) * f z
  · exact Finset.sum_congr rfl fun z _ =>
      (mul_assoc _ _ _).symm.trans (congrArg (· * f z) (expansion hd a b c e z))
  simp only [add_mul, sub_mul, ite_mul, zero_mul, one_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Fintype.sum_ite_eq]

variable (X Y : Matrix (Fin d) (Fin d) ℂ)

private theorem direct :
    (∑ a, ∑ b, ∑ c, ∑ e, X a b * Y c e * star (X a b * Y c e)) =
    (Xᴴ * X).trace * (Yᴴ * Y).trace := by
  rw [Matrix.trace_mul_comm _ X, Matrix.trace_mul_comm _ Y, mul_comm (X * Xᴴ).trace]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_mul', Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
  ring

private theorem first_swap :
    (∑ a, ∑ b, ∑ c, ∑ e, X a b * Y c e * star (X c b * Y a e)) =
    ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).trace := by
  rw [Matrix.trace_mul_comm, ← Finset.sum_comm_cycle]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_mul', star_sum, star_star, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  ring

private theorem second_swap :
    (∑ a, ∑ b, ∑ c, ∑ e, X a b * Y c e * star (X a e * Y c b)) =
    ((X * Yᴴ)ᴴ * (X * Yᴴ)).trace := by
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_mul', star_sum, star_star, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private theorem both_swap :
    (∑ a, ∑ b, ∑ c, ∑ e, X a b * Y c e * star (X c e * Y a b)) =
    (Xᴴ * Y).trace * star (Xᴴ * Y).trace := by
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_mul', star_sum, star_star, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
  ring

private theorem raw (hd : 2 ≤ d) (A B : Matrix (Fin 2) (word d 2) ℂ) (i j : Fin 2) :
    (volume d 2 : ℂ) * act A B (copies d 2) (i,j) (i,j) =
    ∑ a, ∑ b, ∑ c, ∑ e, row A i a b * row B j c e *
      (star (row A i a b * row B j c e) - star (row A i c b * row B j a e) -
        star (row A i a e * row B j c b) + star (row A i c e * row B j a b)) := by
  let f (z : (Fin d × Fin d × Unit) × (Fin d × Fin d × Unit)) := star (A i z.1 * B j z.2)
  have ht : act A B (copies d 2) (i,j) (i,j) =
      ∑ w : (Fin d × Fin d × Unit) × (Fin d × Fin d × Unit),
        A i w.1 * B j w.2 * ∑ z, copies d 2 w z * f z := by
    rw [act, Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
      Matrix.conjTranspose_apply, f]
    rfl
  have sum4 (g : (Fin d × Fin d × Unit) × (Fin d × Fin d × Unit) → ℂ) :
      ∑ x, g x = ∑ a, ∑ b, ∑ c, ∑ e, g ((a,b,()),(c,e,())) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  rw [ht, sum4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [mul_left_comm]
  exact congrArg (A i (a,b,()) * B j (c,e,()) * ·) (contraction hd a b c e f)

/-- The two single-site swaps contribute squared Hilbert–Schmidt norms.
Swapping both sites gives the squared inner product of the two rows. -/
theorem entry (hd : 2 ≤ d) (A B : Matrix (Fin 2) (word d 2) ℂ) (i j : Fin 2) :
    volume d 2 * (act A B (copies d 2) (i,j) (i,j)).re =
      hs2 (row A i) * hs2 (row B j) - hs2 ((row A i)ᴴ * row B j) -
      hs2 (row A i * (row B j)ᴴ) + ‖((row A i)ᴴ * row B j).trace‖^2 := by
  have h := raw hd A B i j
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h
  rw [direct, first_swap, second_swap, both_swap] at h
  have him := (Complex.nonneg_iff.mp
    (Matrix.posSemidef_conjTranspose_mul_self (row A i)).trace_nonneg).2.symm
  rw [mul_comm (volume d 2), ← Complex.re_mul_ofReal, mul_comm _ (volume d 2 : ℂ), h,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.add_re, Complex.sub_re, Complex.sub_re, Complex.mul_re, him, zero_mul, sub_zero,
    Complex.ofReal_re]
  rfl

end E17.Double
