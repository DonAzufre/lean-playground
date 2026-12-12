module

public import LeanPlayground.E17.Cube
public import LeanPlayground.E17.Purity
import Mathlib.Tactic.FinCases

/-! The tensor product of the three skew basis matrices parametrizes the
entire support. Each independent skew entry occurs twice in the norm. -/

@[expose] public noncomputable section
namespace E17
open Matrix Purity

variable {H : Type} [Fintype H]

private def joinBasis (D : H → Matrix H H ℂ) (x : Qut × H) :
    Matrix (Qut × H) (Qut × H) ℂ := Matrix.kronecker (eps x.1) (D x.2)

private theorem part_code (D : H → Matrix H H ℂ) (v : Qut → H → ℂ) (i j : Qut) :
    part (code (joinBasis D) (Function.uncurry v)) i j =
      ∑ a : Qut, eps a i j • code D (v a) := by
  ext x y
  simp only [part, code, joinBasis, Matrix.of_apply, Fintype.sum_prod_type, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Function.uncurry_apply_pair, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _

private theorem join_step (D : H → Matrix H H ℂ) (p : ℝ)
    {R : Bi H} {M : Matrix (Qut × H) (Qut × H) ℂ}
    (hm : supported (par (rho 3) R) M)
    (ih : ∀ A, supported R A → ∃ v, A = code D v ∧ hs2 A = p * sqLen v) :
    ∃ w, M = code (joinBasis D) w ∧ hs2 M = p * 2 * sqLen w := by
  obtain ⟨u, hu, nu⟩ := ih _ (part_sup hm 1 2)
  obtain ⟨v, hv, nv⟩ := ih _ (part_sup hm 2 0)
  obtain ⟨w, hw, nw⟩ := ih _ (part_sup hm 0 1)
  refine ⟨Function.uncurry ![u,v,w], ?_, ?_⟩
  · have h (i j : Qut) :
        part M i j = part (code (joinBasis D) (Function.uncurry ![u,v,w])) i j := by
      rw [part_code, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;>
        simp [eps, part_diag hm, part_skew hm 1 0, part_skew hm 0 2, part_skew hm 2 1, hu, hv, hw]
    ext ⟨i,x⟩ ⟨j,y⟩
    exact congrArg (fun A : Matrix H H ℂ => A x y) (h i j)
  · rw [hs_parts hm, nu, nv, nw]
    simp [sqLen, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
    ring

private theorem join_zero (M : Matrix Unit Unit ℂ) :
    ∃ v : Unit → ℂ, M = code (fun _ => (1 : Matrix Unit Unit ℂ)) v ∧
      hs2 M = (2:ℝ)^0 * sqLen v := by
  refine ⟨fun _ => M () (), ?_, ?_⟩
  · ext ⟨⟩ ⟨⟩
    simp [code]
  · simp [hs2, Matrix.trace, Matrix.mul_apply, sqLen, dotProduct]

theorem cube_support (n : ℕ) (M : Matrix (word 3 n) (word 3 n) ℂ)
    (h : supported (copies 3 n) M) :
    ∃ v : word 3 n → ℂ, M = code (basis3 n) v ∧ hs2 M = (2:ℝ)^n * sqLen v := by
  induction n with
  | zero => exact join_zero M
  | succ n ih =>
    rw [pow_succ]
    exact join_step (basis3 n) ((2:ℝ)^n) (R := copies 3 n) (M := M) h ih

end E17
