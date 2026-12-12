module

public import LeanPlayground.E17.GridRun
public import LeanPlayground.E17.RunProduct

/-!
# Forgetting the order of messages in a row-sparse tree

The same family of accumulated terminal maps gives both the output
state and the joint effect at the node. At the root this effect is
the identity, giving a row-sparse separable operation.
-/

@[expose] public noncomputable section
namespace E17.Grid
open Matrix
open scoped Kronecker

variable {H : Type} [Fintype H] [DecidableEq H]
    {U V : Matrix H (word 3 2) ℂ} {S : Bi (Fin 2)}

theorem SparseRun.flatten (h : SparseRun U V S) :
    ∃ (I : Type) (_ : Fintype I) (A B : I → Matrix (Fin 2) (word 3 2) ℂ),
      (∀ i, RowSparse (A i)) ∧ (∀ i, RowSparse (B i)) ∧
      (∑ i, (A i ⊗ₖ B i)ᴴ * (A i ⊗ₖ B i) = (U ⊗ₖ V)ᴴ * (U ⊗ₖ V)) ∧
      S = ∑ i, act (A i) (B i) (copies 3 2) := by
  induction h with
  | @done H _ _ U V e huv =>
    obtain ⟨hu,hv⟩ := huv
    refine ⟨Unit, inferInstance, fun _ => relabel e * U, fun _ => relabel e * V,
      fun _ => hu, fun _ => hv, ?_, by simp⟩
    simp only [Fintype.sum_unique, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (relabel e)ᴴ,
      relabel_complete, Matrix.one_mul]
  | @round H J I L _ _ _ _ _ _ U V A B T ha hb _ ih =>
    choose K fk P Q hp hq he hs using ih
    let : ∀ i j, Fintype (K i j) := fk
    let M := Σ i, Σ j, K i j
    let C (t : M) := P t.1 t.2.1 t.2.2
    let D (t : M) := Q t.1 t.2.1 t.2.2
    refine ⟨M, inferInstance, C, D, fun t => hp t.1 t.2.1 t.2.2,
      fun t => hq t.1 t.2.1 t.2.2, ?_, ?_⟩
    · unfold M
      simp only [C, D, Fintype.sum_sigma, he]
      have hh := round_effect ha hb
      simp only [Matrix.mul_kronecker_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      simp only [← Matrix.mul_sum, ← Matrix.mul_assoc _ _ (U ⊗ₖ V), ← Matrix.sum_mul, hh,
        Matrix.mul_one]
    · unfold M
      simp only [C, D, Fintype.sum_sigma, hs]

theorem SparseRun.productTP (h : SparseRun (H := word 3 2) 1 1 S) :
    ∃ (I : Type) (_ : Fintype I) (A B : I → Matrix (Fin 2) (word 3 2) ℂ),
      ProductTP A B ∧ (∀ i, RowSparse (A i)) ∧ (∀ i, RowSparse (B i)) ∧
      S = ∑ i, act (A i) (B i) (copies 3 2) := by
  obtain ⟨I, _, A, B, ha, hb, he, hs⟩ := h.flatten
  exact ⟨I, inferInstance, A, B, by simpa [ProductTP] using he, ha, hb, hs⟩

theorem SparseRun.to_block {δ : ℝ} (h : SparseRun (H := word 3 2) 1 1 S)
    (he : testClose S (bellProj (Fin 2)) δ) : sparseBlock 3 2 1 δ := by
  obtain ⟨I, _, A, B, ht, ha, hb, rfl⟩ := h.productTP
  exact ⟨I, inferInstance, A, B, ht, ha, hb, he⟩

end E17.Grid
