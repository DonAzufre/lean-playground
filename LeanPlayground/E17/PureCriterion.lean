module

public import LeanPlayground.E17.PureSupport
public import LeanPlayground.E17.PureBound

/-!
# A necessary condition at every exact Bell node

For each coefficient matrix in the original support, push its pure state
through the accumulated local filters. The continuation must still be
exact. This gives both Gram inequalities for the filtered matrix.
-/

@[expose] public noncomputable section
namespace E17
open Matrix
open scoped ComplexOrder

variable {H J : Type} [Fintype H] {R : Bi H} {M : Matrix H H ℂ}

theorem supported.of_eigen {c : ℂ} (hc : c ≠ 0) (hm : applyOp R M = c • M) :
    supported R M := by
  refine ⟨c⁻¹ • M, ?_⟩
  have he : applyOp R (c⁻¹ • M) = c⁻¹ • applyOp R M := by
    ext i j
    exact congrFun (Matrix.mulVec_smul R c⁻¹ (fun x => M x.1 x.2)) (i,j)
  rw [he, hm, inv_smul_smul₀ hc]

theorem supported.supportLE (hm : supported R M) (hp : R.PosSemidef) :
    SupportLE (pureMatrix M) R := by
  obtain ⟨Z,rfl⟩ := hm
  exact SupportLE.pure hp (v := fun x => Z x.1 x.2) rfl

variable [Fintype J] [DecidableEq J] {A B : Matrix J H ℂ} {S : Bi (Fin 2)}

theorem Run.pure_of_supported (h : Run (Fin 2) (act A B R) S)
    (hp : R.PosSemidef) (he : S.trace.re * 2 = overlap S) (hm : supported R M) :
    ∃ T, Run (Fin 2) (pureMatrix (A * M * Bᵀ)) T ∧ T.trace.re * 2 = overlap T := by
  rw [← act_pureMatrix]
  exact h.exact_of_support (hp.mul_mul_conjTranspose_same (Matrix.kronecker A B)) he
    (SupportLE.act (hm.supportLE hp) A B)

theorem Run.supported_bound (h : Run (Fin 2) (act A B R) S)
    (hp : R.PosSemidef) (he : S.trace.re * 2 = overlap S) (hm : supported R M)
    (v : J → ℂ) :
    2 * (∑ i, ‖((A * M * Bᵀ) *ᵥ v) i‖^2) ≤ hs2 (A * M * Bᵀ) * (∑ i, ‖v i‖^2) := by
  obtain ⟨T, ht, hf⟩ := h.pure_of_supported hp he hm
  exact ht.pure_bound hf v

theorem Run.supported_bound_adjoint (h : Run (Fin 2) (act A B R) S)
    (hp : R.PosSemidef) (he : S.trace.re * 2 = overlap S) (hm : supported R M)
    (v : J → ℂ) :
    2 * (∑ i, ‖((A * M * Bᵀ)ᴴ *ᵥ v) i‖^2) ≤ hs2 (A * M * Bᵀ) * (∑ i, ‖v i‖^2) := by
  obtain ⟨T, ht, hf⟩ := h.pure_of_supported hp he hm
  exact ht.pure_bound_adjoint hf v

end E17
