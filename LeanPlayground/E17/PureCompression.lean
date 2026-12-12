module

public import LeanPlayground.E17.PureCriterion
public import LeanPlayground.E17.PureTangent
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Compression to a subspace of maximal Schmidt weight

The coefficient matrices in an input support form a linear space. At a
saturated direction the linear part of the Schmidt bound vanishes. On a
subspace of such directions, polarization gives a matrix identity.
-/
@[expose] public noncomputable section
namespace E17
open Matrix
open scoped ComplexOrder

variable {H J K : Type} [Fintype H] [Fintype J] [Fintype K]
    {R : Bi H} {M N : Matrix H H ℂ} {A B : Matrix J H ℂ} {S : Bi (Fin 2)}

theorem supported.line (hm : supported R M) (hn : supported R N) (t : ℂ) :
    supported R (M + t • N) := by
  obtain ⟨X,rfl⟩ := hm
  obtain ⟨Y,rfl⟩ := hn
  refine ⟨X + t • Y, ?_⟩
  ext i j
  let x := fun z : H × H => X z.1 z.2
  let y := fun z : H × H => Y z.1 z.2
  change (R *ᵥ x + t • (R *ᵥ y)) (i,j) = (R *ᵥ (x + t • y)) (i,j)
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]

theorem Run.schmidt_line [DecidableEq J] (h : Run (Fin 2) (act A B R) S)
    (hp : R.PosSemidef) (he : S.trace.re * 2 = overlap S)
    (hm : supported R M) (hn : supported R N) (t : ℂ) (z : J → ℂ) :
    2 * sqLen ((A * M * Bᵀ + t • (A * N * Bᵀ))ᴴ *ᵥ z) ≤
      hs2 (A * M * Bᵀ + t • (A * N * Bᵀ)) * sqLen z := by
  have e (v : J → ℂ) : (∑ i, ‖v i‖^2) = sqLen v := by
    simp [sqLen, dotProduct, Complex.re_sum, Complex.conj_mul', ← Complex.ofReal_pow]
  simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,e]
    using h.supported_bound_adjoint hp he (hm.line hn t) z

theorem compressed_form {L : Matrix J J ℂ} {C : Matrix J K ℂ}
    (hq : ∀ v, (2 : ℂ) * (star (C *ᵥ v) ⬝ᵥ L *ᵥ (C *ᵥ v)) =
      L.trace * (star (C *ᵥ v) ⬝ᵥ C *ᵥ v)) :
    (2:ℂ) • (Cᴴ * L * C) = L.trace • (Cᴴ * C) := by
  apply sub_eq_zero.mp
  apply Wedge.quadratic_zero
  intro v
  have hh := hq v
  simp only [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.mul_assoc] at hh
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, sub_eq_zero]
  exact hh

theorem low_rank_compression {L : Matrix J J ℂ} {C : Matrix J K ℂ}
    (he : (2:ℂ) • (Cᴴ * L * C) = L.trace • (Cᴴ * C))
    (hr : L.rank < C.rank) : L.trace = 0 ∧ Cᴴ * L * C = 0 := by
  have ht : L.trace = 0 := by
    by_contra hn
    have hh := congrArg Matrix.rank he
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero
      (by norm_num : (2:ℂ) ≠ 0)), Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero hn), Matrix.rank_conjTranspose_mul_self] at hh
    exact hr.not_ge (hh.symm.le.trans
      ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)))
  rw [ht,zero_smul] at he
  exact ⟨ht,(smul_eq_zero.mp he).resolve_left (by norm_num)⟩

/-- The restriction of the mixed matrix to every saturated subspace
is proportional to the metric of that subspace. -/
theorem Run.tangent [DecidableEq J] (h : Run (Fin 2) (act A B R) S)
    (hp : R.PosSemidef) (he : S.trace.re * 2 = overlap S)
    (hm : supported R M) (hn : supported R N) (C : Matrix J K ℂ)
    (hs : ∀ v, 2 * sqLen ((A * M * Bᵀ)ᴴ *ᵥ (C *ᵥ v)) =
      hs2 (A * M * Bᵀ) * sqLen (C *ᵥ v)) :
    let L := (A * N * Bᵀ) * (A * M * Bᵀ)ᴴ
    (2:ℂ) • (Cᴴ * L * C) = L.trace • (Cᴴ * C) :=
  compressed_form fun v => pure_tangent (h.schmidt_line hp he hm hn) (C *ᵥ v) (hs v)

theorem Run.tangent_zero [DecidableEq J] (h : Run (Fin 2) (act A B R) S)
    (hp : R.PosSemidef) (he : S.trace.re * 2 = overlap S)
    (hm : supported R M) (hn : supported R N) (C : Matrix J K ℂ)
    (hs : ∀ v, 2 * sqLen ((A * M * Bᵀ)ᴴ *ᵥ (C *ᵥ v)) =
      hs2 (A * M * Bᵀ) * sqLen (C *ᵥ v))
    (hr : ((A * N * Bᵀ) * (A * M * Bᵀ)ᴴ).rank < C.rank) :
    let L := (A * N * Bᵀ) * (A * M * Bᵀ)ᴴ
    L.trace = 0 ∧ Cᴴ * L * C = 0 :=
  low_rank_compression (h.tangent hp he hm hn C hs) hr

end E17
