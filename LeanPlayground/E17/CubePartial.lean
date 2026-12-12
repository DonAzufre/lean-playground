module

public import LeanPlayground.E17.Cube
import Mathlib.Tactic.FinCases

/-!
# A partial-transpose certificate for the third moment

The alternating tensor maps a pair of qutrits into three registers,
with squared norm scaled by two. Conjugating the antisymmetric
operator with this map produces a scalar multiple of a projection.
The local partial transpose is the complementary projection, scaled
by two.
-/

@[expose] public noncomputable section

namespace E17
open Matrix
open scoped ComplexOrder

namespace CubePartial

private theorem eps_real (i j k : Qut) : star (eps i j k) = eps i j k := by
  simp [eps, apply_ite (star : ℂ → ℂ)]

set_option maxHeartbeats 700000 in
private theorem eps_inner (i j : Qut) :
    (∑ a, ∑ b, eps i a b * eps j a b) = if i = j then 2 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_three, eps]

set_option maxHeartbeats 3000000 in
private theorem eps_contract (a b c d : Qut) :
    (∑ i, eps i a b * eps i c d) = wedge 3 (a,b) (c,d) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Fin.sum_univ_three, eps, wedge]

private def W : Matrix (Tri Qut) (Qut × Qut) ℂ :=
  Matrix.of fun a x => if a.1 = x.1 then eps x.2 a.2.1 a.2.2 else 0

private theorem W_gram : Wᴴ * W = (2 : ℂ) • (1 : Bi Qut) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    W, Matrix.of_apply, apply_ite (star : ℂ → ℂ), star_zero, eps_real, Matrix.smul_apply,
    Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
  by_cases hik : i = k
  · subst k
    simp [ite_mul, mul_ite, eps_inner]
  · simp [ite_mul, mul_ite, hik, Ne.symm hik]

private theorem wedge_apply {X : Type} (U : Matrix X (Qut × Qut) ℂ) (x : X) (i j : Qut) :
    (U * wedge 3) x (i,j) = U x (i,j) - U x (j,i) := by
  have h (u : Qut × Qut) : wedge 3 u (i,j) =
      (if u = (i,j) then 1 else 0) - (if u = (j,i) then 1 else 0) := by
    simp [wedge, Prod.ext_iff]
  simp [Matrix.mul_apply, h, mul_sub, Finset.sum_sub_distrib, mul_ite]

private theorem wedge_sq : wedge 3 * wedge 3 = (2 : ℂ) • wedge 3 := by
  ext ⟨a,b⟩ ⟨i,j⟩
  rw [wedge_apply]
  simp only [wedge, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem W_wedge (a b c i j k : Qut) :
    (W * wedge 3 * Wᴴ) (a,b,c) (i,j,k) =
      (if i = a then wedge 3 (b,c) (j,k) else 0) - eps i b c * eps a j k := by
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, wedge_apply, Matrix.conjTranspose_apply, W,
    Matrix.of_apply, apply_ite (star : ℂ → ℂ), star_zero, eps_real, sub_mul,
    Finset.sum_sub_distrib]
  simp [ite_mul, mul_ite, eps_contract, eq_comm]

private def T : COp Qut := (1/2 : ℂ) • (W * wedge 3 * Wᴴ)

private theorem T_hermitian : Tᴴ = T := by
  have h : (wedge 3)ᴴ = wedge 3 := by
    ext ⟨a,b⟩ ⟨i,j⟩
    simp [wedge, apply_ite (star : ℂ → ℂ), eq_comm, and_comm]
  simp [T, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, h, Matrix.mul_assoc]

private theorem T_sq : T * T = (2 : ℂ) • T := by
  have h : W * wedge 3 * Wᴴ * (W * wedge 3 * Wᴴ) =
      W * (wedge 3 * (Wᴴ * W) * wedge 3) * Wᴴ := by
    simp only [Matrix.mul_assoc]
  rw [T, Matrix.smul_mul, Matrix.mul_smul, h, W_gram, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, wedge_sq]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1
  norm_num

private theorem triPT_eq : triPT cubeH = (2 : ℂ) • (1 : COp Qut) - T := by
  ext ⟨a,b,c⟩ ⟨i,j,k⟩
  simp only [triPT, cubeH, T, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, W_wedge, Matrix.one_apply, Prod.mk.injEq]
  simp only [@eq_comm _ i a]
  split <;> ring

private theorem psd_of_sq {X : COp Qut} (h : Xᴴ = X) (h' : X * X = (2 : ℂ) • X) :
    X.PosSemidef := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self X
  rw [h, h'] at hp
  have hhalf : 0 ≤ (2 : ℂ)⁻¹ := inv_nonneg.mpr (by norm_num)
  simpa [smul_smul] using hp.smul hhalf

private theorem complement : ((2 : ℂ) • (1 : COp Qut) - T).PosSemidef := by
  apply psd_of_sq
  · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      T_hermitian]
    norm_num
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, T_sq, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
      sub_self, sub_zero, smul_sub]

end CubePartial

open CubePartial in
theorem cube_partial :
    (triPT cubeH).PosSemidef ∧ ((2:ℝ) • (1 : COp Qut) - triPT cubeH).PosSemidef := by
  rw [triPT_eq, show (2:ℝ) • (1 : COp Qut) = (2:ℂ) • (1 : COp Qut) by
    rw [two_smul, two_smul], sub_sub_cancel]
  exact ⟨complement, psd_of_sq T_hermitian T_sq⟩

end E17
