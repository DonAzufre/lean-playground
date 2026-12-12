module

public import LeanPlayground.E17.MergeBasic

/-!
# A contractive decoder for a linear sketch

Write A for the sketch restricted to the desired subspace. The linear map
W solving (1+AᵀA) W = 2Aᵀ has singular values 2s/(1+s²), so it contracts
and is nearly an inverse where the sketch preserves inner products.
The proofs below only require sums of squares and the normal equation.
-/

@[expose] public noncomputable section
namespace E17.Merge
open Matrix
open scoped ComplexOrder

variable {H K : Type} [Fintype H] [Fintype K]

private theorem dot_nn (x : H → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem dot_diff (x y : H → ℝ) :
    (x - y) ⬝ᵥ (x - y) = x ⬝ᵥ x - 2 * (x ⬝ᵥ y) + y ⬝ᵥ y := by
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm y x]
  ring

private theorem dot_balance (A : Matrix K H ℝ) (z : H → ℝ) (y : K → ℝ)
    (e : H → ℝ)
    (he : z + Aᵀ *ᵥ (A *ᵥ z) = Aᵀ *ᵥ y + Aᵀ *ᵥ y + e) :
    z ⬝ᵥ z + (y - A *ᵥ z) ⬝ᵥ (y - A *ᵥ z) = y ⬝ᵥ y + z ⬝ᵥ e := by
  have h := congrArg (fun a => z ⬝ᵥ a) he
  simp only [dotProduct_add, dotProduct_transpose_mulVec] at h
  rw [dot_diff]
  linarith only [h]

private theorem energy_dot (x : H → ℝ) : energy x = x ⬝ᵥ x := by
  simp only [energy, sq, dotProduct]

private theorem error_bound (A : Matrix K H ℝ) (z : H → ℝ) (y : K → ℝ)
    (r u : H → ℝ)
    (he : z + Aᵀ *ᵥ (A *ᵥ z) = Aᵀ *ᵥ y + Aᵀ *ᵥ y + (r - u)) :
    energy z ≤ 4 * (energy u + energy y + energy r) := by
  have hb := dot_balance A z y (r - u) he
  have hz := dot_nn (z - (r - u))
  have hr := dot_nn (r + u)
  rw [dot_diff, dot_diff] at hz
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm u r] at hr
  simp only [energy_dot]
  linarith only [hb, hz, hr, dot_nn (y - A *ᵥ z), dot_nn u, dot_nn y, dot_nn r]

variable [DecidableEq H]

private def invGram (A : Matrix K H ℝ) := (1 + Aᵀ * A)⁻¹

private def recov (A : Matrix K H ℝ) := invGram A * (Aᵀ + Aᵀ)

private theorem normal (A : Matrix K H ℝ) (y : K → ℝ) :
    recov A *ᵥ y + Aᵀ *ᵥ (A *ᵥ (recov A *ᵥ y)) = Aᵀ *ᵥ y + Aᵀ *ᵥ y := by
  have h : (1 + Aᵀ * A).PosDef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self A)
  have e : (1 + Aᵀ * A) * recov A = Aᵀ + Aᵀ := by
    rw [recov, invGram, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit), Matrix.one_mul]
  simpa only [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
    using congrArg (fun M => M *ᵥ y) e

private theorem recov_bound (A : Matrix K H ℝ) (y : K → ℝ) :
    (recov A *ᵥ y) ⬝ᵥ (recov A *ᵥ y) ≤ y ⬝ᵥ y := by
  have hb := dot_balance A (recov A *ᵥ y) y 0 (by rw [normal, add_zero])
  rw [dotProduct_zero, add_zero] at hb
  exact (le_add_of_nonneg_right (dot_nn _)).trans_eq hb

/-- Decoding through a fixed projection. The three errors are the lost part of
the input, its sketch, and the distortion of the projected Gram matrix. -/
theorem decoder (P : Matrix H H ℝ) (hs : Pᵀ = P) (hi : P * P = P)
    (M : Matrix K H ℝ) :
    ∃ W : Matrix H K ℝ, Contractive W ∧ ∀ v,
      energy (W *ᵥ (M *ᵥ v) - v) ≤ 4 * (energy (v - P *ᵥ v) +
        energy (M *ᵥ (v - P *ᵥ v)) + energy (P *ᵥ ((Mᵀ * M - 1) *ᵥ (P *ᵥ v)))) := by
  let A := M * P
  refine ⟨recov A, ?_, ?_⟩
  · intro y
    rw [energy_dot, energy_dot]
    exact recov_bound A y
  intro v
  apply error_bound A
  have hr : P *ᵥ ((Mᵀ * M - 1) *ᵥ (P *ᵥ v)) = Aᵀ *ᵥ (A *ᵥ v) - P *ᵥ v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub]
    simp only [A, Matrix.transpose_mul, hs, Matrix.mulVec_mulVec, hi, Matrix.mul_assoc]
  rw [hr]
  simp only [Matrix.mulVec_sub]
  rw [Matrix.mulVec_mulVec v M P]
  have hn := normal A (M *ᵥ v)
  funext i
  have h := congrFun hn i
  simp only [Pi.sub_apply, Pi.add_apply] at h ⊢
  linarith only [h]

end E17.Merge
