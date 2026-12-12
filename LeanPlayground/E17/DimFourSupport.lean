module

public import LeanPlayground.E17.DimFourBasic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Choose

/-!
# The support of tensor powers of the four-dimensional antisymmetric state

The six strictly upper blocks of a supported matrix determine its leading
site. Each lies in the support on the remaining sites and contributes
twice to the squared Hilbert–Schmidt norm.
-/

@[expose] public noncomputable section
namespace E17.DimFour
open Matrix

variable {H J : Type} [Fintype H] [Fintype J]

private def part (M : Matrix (Site × H) (Site × H) ℂ) (i j : Site) : Matrix H H ℂ :=
  Matrix.of fun x y => M (i,x) (j,y)

private theorem part_image (R : Bi H) (Z : Matrix (Site × H) (Site × H) ℂ)
    (i j : Site) :
    part (applyOp (par (rho 4) R) Z) i j =
      applyOp R (((4 : ℂ) * (4 - 1))⁻¹ • (part Z i j - part Z j i)) := by
  ext x y
  let e := Equiv.prodProdProdComm Site H Site H
  have eh := e.symm.sum_comp fun a =>
    par (rho 4) R ((i,x),(j,y)) a * Z a.1 a.2
  simp only [part, applyOp, Matrix.of_apply, mulVec, dotProduct]
  rw [← eh]
  change (∑ a : (Site × Site) × H × H,
      rho 4 (i,j) a.1 * R (x,y) a.2 * Z (a.1.1,a.2.1) (a.1.2,a.2.2)) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simp [Fintype.sum_prod_type, rho, wedge, mul_sub, sub_mul, mul_ite, ite_mul, ite_and,
    Finset.sum_sub_distrib]
  ring

variable {R : Bi H} {M : Matrix (Site × H) (Site × H) ℂ}

private theorem part_skew (hm : supported (par (rho 4) R) M) (i j : Site) :
    part M i j = -part M j i := by
  obtain ⟨Z, rfl⟩ := hm
  rw [part_image, part_image, ← neg_sub (part Z j i), smul_neg]
  ext x y
  simp [applyOp, Matrix.mulVec, dotProduct]

private theorem part_diag (hm : supported (par (rho 4) R) M) (i : Site) :
    part M i i = 0 := by
  obtain ⟨Z, rfl⟩ := hm
  rw [part_image, sub_self, smul_zero]
  ext x y
  simp [applyOp, Matrix.mulVec, dotProduct]

private theorem part_sup (hm : supported (par (rho 4) R) M) (i j : Site) :
    supported R (part M i j) := by
  obtain ⟨Z, rfl⟩ := hm
  exact ⟨_, part_image R Z i j⟩

private theorem hs_parts (hm : supported (par (rho 4) R) M) :
    hs2 M = 2 * ∑ a, hs2 (part M (lo a) (hi a)) := by
  have h : hs2 M = ∑ j : Site, ∑ i : Site, hs2 (part M i j) := by
    simp only [hs2, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, part, Matrix.of_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact Finset.sum_comm
  have hn (A : Matrix H H ℂ) : hs2 (-A) = hs2 A := by simp [hs2]
  have hz : hs2 (0 : Matrix H H ℂ) = 0 := by simp [hs2]
  rw [h]
  simp [Fin.sum_univ_succ, lo, hi, part_diag hm, part_skew hm 1 0, part_skew hm 2 0,
    part_skew hm 3 0, part_skew hm 2 1, part_skew hm 3 1, part_skew hm 3 2, hn, hz]
  ring

private theorem edge_expansion (hm : supported (par (rho 4) R) M) (i j : Site) :
    part M i j = ∑ a, edgeMat a i j • part M (lo a) (hi a) := by
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_succ, edgeMat, lo, hi, part_diag hm, part_skew hm 1 0, part_skew hm 2 0,
      part_skew hm 3 0, part_skew hm 2 1, part_skew hm 3 1, part_skew hm 3 2]

private def joinBasis (D : J → Matrix H H ℂ) (x : Edge × J) :
    Matrix (Site × H) (Site × H) ℂ := Matrix.kronecker (edgeMat x.1) (D x.2)

omit [Fintype H] in
private theorem part_encode (D : J → Matrix H H ℂ) (v : Edge → J → ℂ) (i j : Site) :
    part (encode (joinBasis D) (Function.uncurry v)) i j =
      ∑ a : Edge, edgeMat a i j • encode D (v a) := by
  ext x y
  simp only [part, encode, joinBasis, Matrix.of_apply, Fintype.sum_prod_type, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Function.uncurry_apply_pair, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _

private theorem join_step (D : J → Matrix H H ℂ) (p : ℝ)
    (hm : supported (par (rho 4) R) M)
    (ih : ∀ A, supported R A → ∃ v, A = encode D v ∧ hs2 A = p * sqLen v) :
    ∃ w, M = encode (joinBasis D) w ∧ hs2 M = p * 2 * sqLen w := by
  choose v hv nv using fun a : Edge => ih _ (part_sup hm (lo a) (hi a))
  refine ⟨Function.uncurry v, ?_, ?_⟩
  · have h (i j : Site) :
        part M i j = part (encode (joinBasis D) (Function.uncurry v)) i j := by
      rw [edge_expansion hm, part_encode]
      simp_rw [hv]
    ext ⟨i,x⟩ ⟨j,y⟩
    exact congrArg (fun A : Matrix H H ℂ => A x y) (h i j)
  · rw [hs_parts hm]
    simp_rw [nv]
    simp only [sqLen, dotProduct, Fintype.sum_prod_type, Function.uncurry_apply_pair,
      Pi.star_apply, Complex.re_sum, ← Finset.mul_sum]
    ring

private theorem join_zero (M : Matrix Unit Unit ℂ) :
    ∃ v : Unit → ℂ, M = encode (fun _ => (1 : Matrix Unit Unit ℂ)) v ∧
      hs2 M = (2:ℝ)^0 * sqLen v := by
  refine ⟨fun _ => M () (), ?_, ?_⟩
  · ext ⟨⟩ ⟨⟩
    simp [encode]
  · simp [hs2, Matrix.trace, Matrix.mul_apply, sqLen, dotProduct]

theorem support (n : ℕ) (M : Matrix (word 4 n) (word 4 n) ℂ)
    (h : supported (copies 4 n) M) :
    ∃ v : word 6 n → ℂ, M = encode (basis n) v ∧ hs2 M = (2:ℝ)^n * sqLen v := by
  induction n with
  | zero => exact join_zero M
  | succ n ih =>
    rw [pow_succ]
    exact join_step (basis n) ((2:ℝ)^n) (R := copies 4 n) (M := M) h ih

end E17.DimFour
