module

public import LeanPlayground.E17.Forms
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# A trace bound for matrices of rank at most two

Projecting onto the range lets Hilbert–Schmidt Cauchy–Schwarz count only
the active dimensions. Applying this bound on both sides of a pair of
matrices controls the double exchange term by the two single exchanges.
-/
@[expose] public noncomputable section
namespace E17.Double
open Matrix
open scoped ComplexOrder

variable {d : ℕ}

private theorem project (M : Matrix (Fin d) (Fin d) ℂ) :
    ∃ P : Matrix (Fin d) (Fin d) ℂ, Pᴴ * M = M ∧ hs2 P = (M.rank : ℝ) := by
  let b := EuclideanSpace.basisFun (Fin d) ℂ
  let V := LinearMap.range (Matrix.toLin b.toBasis b.toBasis M)
  let p := V.starProjection.toLinearMap
  let P := LinearMap.toMatrix b.toBasis b.toBasis p
  have hp : LinearMap.IsProj V p :=
    ⟨V.starProjection_apply_mem, fun _ hx => Submodule.starProjection_eq_self_iff.mpr hx⟩
  have hs : Pᴴ = P := by
    ext i j
    simp only [P, Matrix.conjTranspose_apply, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
      ← starRingEnd_apply, inner_conj_symm]
    exact V.inner_starProjection_left_eq_right (b i) (b j)
  have he : P * P = P := by
    apply (Matrix.toLin b.toBasis b.toBasis).injective
    rw [Matrix.toLin_mul b.toBasis b.toBasis b.toBasis]
    simp only [P, Matrix.toLin_toMatrix]
    exact hp.isIdempotentElem
  refine ⟨P, ?_, ?_⟩
  · rw [hs]
    apply (Matrix.toLin b.toBasis b.toBasis).injective
    rw [Matrix.toLin_mul b.toBasis b.toBasis b.toBasis]
    simp only [P, Matrix.toLin_toMatrix]
    exact LinearMap.ext fun x => hp.map_id _ ⟨x,rfl⟩
  · rw [hs2,hs,he]
    unfold P
    rw [← LinearMap.trace_eq_matrix_trace, hp.trace, Complex.natCast_re,
      M.rank_eq_finrank_range_toLin b.toBasis b.toBasis]

private theorem hs_flat (M : Matrix (Fin d) (Fin d) ℂ) :
    hs2 M = ∑ z : Fin d × Fin d, ‖M z.2 z.1‖^2 := by
  simp [hs2, Matrix.trace, Matrix.mul_apply, Complex.re_sum, Fintype.sum_prod_type,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

private theorem tr_cs (P M : Matrix (Fin d) (Fin d) ℂ) :
    ‖(Pᴴ * M).trace‖^2 ≤ hs2 P * hs2 M := by
  rw [hs_flat,hs_flat]
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun z : Fin d × Fin d => ‖P z.2 z.1‖) (fun z => ‖M z.2 z.1‖))
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (norm_sum_le _ _).trans_eq (by simp)

theorem trace_bound (M : Matrix (Fin d) (Fin d) ℂ) (h : M.rank ≤ 2) :
    ‖M.trace‖^2 ≤ 2 * hs2 M := by
  obtain ⟨P, hp, he⟩ := project M
  have ht := tr_cs P M
  rw [hp, he] at ht
  apply ht.trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h)
    (by rw [hs_flat]; exact Finset.sum_nonneg fun z _ => sq_nonneg _)

theorem cancel (x y : Matrix (Fin d) (Fin d) ℂ) (h : x.rank ≤ 2) :
    ‖(xᴴ * y).trace‖^2 ≤ hs2 (xᴴ * y) + hs2 (x * yᴴ) := by
  have ha := trace_bound (xᴴ * y) ((rank_mul_le_left _ _).trans (by rwa [rank_conjTranspose]))
  have hb := trace_bound (x * yᴴ) ((rank_mul_le_left _ _).trans h)
  have he : (x * yᴴ).trace = star (xᴴ * y).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  rw [he,norm_star] at hb
  linarith only [ha,hb]

end E17.Double
