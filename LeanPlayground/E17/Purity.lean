module

public import LeanPlayground.E17.Forms
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Reduced purity on tensor powers of the qutrit antisymmetric space

Decompose a coefficient matrix by the two leading qutrit indices. The three
distinct blocks of a skew array each lie in the previous support. The diagonal
blocks of its reduced matrix are sums of two Gram matrices, and each
off-diagonal block is a single product. Hilbert–Schmidt Cauchy–Schwarz
bounds both contributions using the same induction hypothesis.
-/

@[expose] public noncomputable section
namespace E17
open Matrix
open scoped ComplexOrder

namespace Purity

variable {H : Type} [Fintype H]

private theorem sq_nonneg' (A : Matrix H H ℂ) : 0 ≤ hs2 A :=
  (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg).1

private theorem tr_sym (A B : Matrix H H ℂ) :
    (Bᴴ * A).trace.re = (Aᴴ * B).trace.re := by
  calc
    _ = (Aᴴ * B)ᴴ.trace.re := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
    _ = _ := by rw [trace_conjTranspose, Complex.star_def, Complex.conj_re]

private theorem hs_cauchy (A B : Matrix H H ℂ) :
    (Aᴴ * B).trace.re ^ 2 ≤ hs2 A * hs2 B := by
  have h : ∀ t : ℝ, 0 ≤ hs2 A * (t * t) + (2 * (Aᴴ * B).trace.re) * t + hs2 B := by
    intro t
    have h0 := sq_nonneg' (t • A + B)
    simp only [hs2, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul, tr_sym A B] at h0
    unfold hs2
    linarith only [h0]
  have hh := discrim_le_zero h
  unfold discrim at hh
  linarith only [hh]

private theorem weighted {A B : Matrix H H ℂ} {p x y : ℝ} (hp : 0 ≤ p)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : p * hs2 A ≤ x ^ 2) (hb : p * hs2 B ≤ y ^ 2) :
    p * (Aᴴ * B).trace.re ≤ x * y := by
  rcases le_total (p * (Aᴴ * B).trace.re) 0 with h|h
  · exact h.trans (mul_nonneg hx hy)
  apply (sq_le_sq₀ h (mul_nonneg hx hy)).mp
  calc
    _ = p ^ 2 * (Aᴴ * B).trace.re ^ 2 := mul_pow _ _ _
    _ ≤ p ^ 2 * (hs2 A * hs2 B) := mul_le_mul_of_nonneg_left (hs_cauchy A B) (sq_nonneg p)
    _ = (p * hs2 A) * (p * hs2 B) := by ring
    _ ≤ x ^ 2 * y ^ 2 := mul_le_mul ha hb (mul_nonneg hp (sq_nonneg' B)) (sq_nonneg x)
    _ = _ := (mul_pow _ _ _).symm

private theorem diag {A B : Matrix H H ℂ} {p : ℝ} (hp : 0 ≤ p)
    (ha : p * fourth A ≤ hs2 A ^ 2) (hb : p * fourth B ≤ hs2 B ^ 2) :
    p * hs2 (A * Aᴴ + B * Bᴴ) ≤ (hs2 A + hs2 B) ^ 2 := by
  have hc := weighted hp (sq_nonneg' A) (sq_nonneg' B)
    (A := A * Aᴴ) (B := B * Bᴴ) ha hb
  unfold fourth at ha hb
  rw [hs2, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re,
    Complex.add_re, tr_sym (A * Aᴴ) (B * Bᴴ)]
  change p * (hs2 (A * Aᴴ) + _ + (_ + hs2 (B * Bᴴ))) ≤ _
  linarith only [ha,hb,hc]

private theorem swap_gram (A : Matrix H H ℂ) : hs2 (Aᴴ * A) = fourth A := by
  simp only [fourth, hs2, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Aᴴ]
  simp only [Matrix.mul_assoc]

private theorem offdiag {A B : Matrix H H ℂ} {p : ℝ} (hp : 0 ≤ p)
    (ha : p * fourth A ≤ hs2 A ^ 2) (hb : p * fourth B ≤ hs2 B ^ 2) :
    p * hs2 (A * Bᴴ) ≤ hs2 A * hs2 B := by
  rw [← swap_gram] at ha hb
  have hc := weighted hp (sq_nonneg' A) (sq_nonneg' B) ha hb
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hc
  rw [hs2, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc] at hc ⊢
  rw [Matrix.trace_mul_comm Aᴴ] at hc
  simpa only [Matrix.mul_assoc] using hc


def part (M : Matrix (Fin 3 × H) (Fin 3 × H) ℂ) (i j : Fin 3) : Matrix H H ℂ :=
  Matrix.of fun x y => M (i,x) (j,y)

private theorem total (M : Matrix (Fin 3 × H) (Fin 3 × H) ℂ) :
    hs2 M = ∑ j : Fin 3, ∑ i : Fin 3, hs2 (part M i j) := by
  simp only [hs2, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, part, Matrix.of_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_comm

private theorem gram (M : Matrix (Fin 3 × H) (Fin 3 × H) ℂ) (i j : Fin 3) :
    part (M * Mᴴ) i j = ∑ k : Fin 3, part M i k * (part M j k)ᴴ := by
  ext x y
  simp only [part, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Matrix.sum_apply]

private theorem hs_neg (A : Matrix H H ℂ) : hs2 (-A) = hs2 A := by
  simp [hs2]

private theorem hs_zero : hs2 (0 : Matrix H H ℂ) = 0 := by
  simp [hs2]

private theorem part_image (R : Bi H) (Z : Matrix (Fin 3 × H) (Fin 3 × H) ℂ)
    (i j : Fin 3) :
    part (applyOp (par (rho 3) R) Z) i j =
      applyOp R (((3 : ℂ) * (3 - 1))⁻¹ • (part Z i j - part Z j i)) := by
  ext x y
  let e := Equiv.prodProdProdComm (Fin 3) H (Fin 3) H
  have eh := e.symm.sum_comp fun a =>
    par (rho 3) R ((i,x),(j,y)) a * Z a.1 a.2
  simp only [part, applyOp, Matrix.of_apply, mulVec, dotProduct]
  rw [← eh]
  change (∑ a : (Fin 3 × Fin 3) × H × H,
      rho 3 (i,j) a.1 * R (x,y) a.2 * Z (a.1.1,a.2.1) (a.1.2,a.2.2)) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simp [Fintype.sum_prod_type, rho, wedge, mul_sub, sub_mul, mul_ite, ite_mul, ite_and,
    Finset.sum_sub_distrib]
  ring

theorem part_skew {R : Bi H} {M : Matrix (Fin 3 × H) (Fin 3 × H) ℂ}
    (hm : supported (par (rho 3) R) M) (i j : Fin 3) :
    part M i j = -part M j i := by
  obtain ⟨Z, rfl⟩ := hm
  rw [part_image, part_image, ← neg_sub (part Z j i), smul_neg]
  ext x y
  simp [applyOp, Matrix.mulVec, dotProduct]

theorem part_diag {R : Bi H} {M : Matrix (Fin 3 × H) (Fin 3 × H) ℂ}
    (hm : supported (par (rho 3) R) M) (i : Fin 3) : part M i i = 0 := by
  obtain ⟨Z, rfl⟩ := hm
  rw [part_image, sub_self, smul_zero]
  ext x y
  simp [applyOp, Matrix.mulVec, dotProduct]

theorem part_sup {R : Bi H} {M : Matrix (Fin 3 × H) (Fin 3 × H) ℂ}
    (hm : supported (par (rho 3) R) M) (i j : Fin 3) : supported R (part M i j) := by
  obtain ⟨Z, rfl⟩ := hm
  exact ⟨_, part_image R Z i j⟩

/-- The three cyclic off-diagonal blocks determine the squared length. -/
theorem hs_parts {R : Bi H} {M : Matrix (Fin 3 × H) (Fin 3 × H) ℂ}
    (hm : supported (par (rho 3) R) M) :
    hs2 M = 2 * (hs2 (part M 1 2) + hs2 (part M 2 0) + hs2 (part M 0 1)) := by
  rw [total]
  simp only [Fin.sum_univ_three, part_diag hm, part_skew hm 1 0, part_skew hm 0 2,
    part_skew hm 2 1, hs_neg, hs_zero]
  ring

private theorem step {R : Bi H} {M : Matrix (Fin 3 × H) (Fin 3 × H) ℂ}
    (hm : supported (par (rho 3) R) M) {p : ℝ} (hp : 0 ≤ p)
    (ih : ∀ A, supported R A → p * fourth A ≤ hs2 A ^ 2) :
    p * 2 * fourth M ≤ hs2 M ^ 2 := by
  have ha := ih _ (part_sup hm 0 1)
  have hb := ih _ (part_sup hm 0 2)
  have hc := ih _ (part_sup hm 1 2)
  rw [fourth, total, total M]
  simp only [Fin.sum_univ_three, gram, part_diag hm, part_skew hm 1 0, part_skew hm 2 0,
    part_skew hm 2 1, Matrix.conjTranspose_neg, Matrix.conjTranspose_zero, Matrix.zero_mul,
    Matrix.mul_zero, zero_add, add_zero, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_zero, hs_neg, hs_zero]
  linarith only [diag hp ha hb, diag hp ha hc, diag hp hb hc,
    offdiag hp ha hb, offdiag hp hb ha, offdiag hp ha hc, offdiag hp hc ha,
    offdiag hp hb hc, offdiag hp hc hb]

private theorem scalar (M : Matrix Unit Unit ℂ) : fourth M = hs2 M ^ 2 := by
  simp [fourth, hs2, Matrix.trace, Matrix.mul_apply,
    Complex.mul_re, Complex.mul_im]
  ring

end Purity

/-- A vector in the support of n antisymmetric qutrit pairs has reduced purity
at most 2⁻ⁿ after normalization. The homogeneous form also covers zero. -/
theorem purity (n : ℕ) (M : Matrix (word 3 n) (word 3 n) ℂ)
    (h : supported (copies 3 n) M) : (2 : ℝ)^n * fourth M ≤ (hs2 M)^2 := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
    exact (Purity.scalar M).le
  | succ n ih =>
    rw [pow_succ]
    exact Purity.step (R := copies 3 n) (M := M) h (pow_nonneg (by norm_num) n) ih

end E17
