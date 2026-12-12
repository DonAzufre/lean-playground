module

public import LeanPlayground.E17.Separable

/-!
# Flattening a finite adaptive protocol

The product Kraus operators are indexed by complete transcripts. The
continuation after each outcome can have its own finite transcript type.
Completeness is preserved when all continuations are attached to a round.
-/

@[expose] public noncomputable section

namespace E17

open Matrix
open scoped Kronecker

private theorem round_effect {H J I L : Type} [DecidableEq H] [Fintype J] [Fintype I] [Fintype L]
    {A : I → Matrix J H ℂ} {B : I → L → Matrix J H ℂ}
    (ha : Complete A) (hb : ∀ i, Complete (B i)) :
    ∑ i, ∑ j, (A i ⊗ₖ B i j)ᴴ * (A i ⊗ₖ B i j) = 1 := by
  unfold Complete at ha hb
  have he : ((∑ i, (A i)ᴴ * A i) ⊗ₖ (1 : Matrix H H ℂ)) =
      ∑ i, ∑ j, ((A i)ᴴ * A i) ⊗ₖ ((B i j)ᴴ * B i j) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [Matrix.sum_apply, Matrix.kronecker_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, ← Matrix.sum_apply, hb i]
  rw [ha, Matrix.one_kronecker_one] at he
  simpa only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul] using he.symm

private theorem extend_effect {H J O K : Type} [Fintype J] [DecidableEq J] [Fintype O]
    [Fintype K] (U V : Matrix J H ℂ) {P Q : K → Matrix O J ℂ} (h : ProductTP P Q) :
    ∑ k, ((P k * U) ⊗ₖ (Q k * V))ᴴ * ((P k * U) ⊗ₖ (Q k * V)) =
      (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) := by
  unfold ProductTP at h
  simp only [Matrix.mul_kronecker_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simp only [← Matrix.mul_sum, ← Matrix.mul_assoc _ _ (U ⊗ₖ V), ← Matrix.sum_mul, h,
    Matrix.mul_one]

variable {H O : Type} [Fintype H] [Fintype O] [DecidableEq H] [DecidableEq O]
    {R : Bi H} {S : Bi O}

/-- Every finite LOCC execution has an exact representation by a complete
family of product operators, including all failure transcripts. -/
theorem Run.productTP (h : Run O R S) :
    ∃ (I : Type) (_ : Fintype I) (A B : I → Matrix O H ℂ),
      ProductTP A B ∧ S = ∑ i, act (A i) (B i) R := by
  induction h with
  | done R e =>
    refine ⟨Unit, inferInstance, fun _ => relabel e, fun _ => relabel e, ?_, by simp⟩
    simp [ProductTP, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      relabel_complete]
  | @round H J I L _ _ _ _ _ _ R A B S ha hb _ ih =>
    choose K fk P Q hp hs using ih
    let : ∀ i j, Fintype (K i j) := fk
    let T := Σ i, Σ j, K i j
    let U (t : T) := P t.1 t.2.1 t.2.2 * A t.1
    let V (t : T) := Q t.1 t.2.1 t.2.2 * B t.1 t.2.1
    refine ⟨T, inferInstance, U, V, ?_, ?_⟩
    · unfold ProductTP T
      simp only [Fintype.sum_sigma, U, V]
      refine Eq.trans ?_ (round_effect ha hb)
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        extend_effect _ _ (hp i j)
    · unfold T
      simp only [Fintype.sum_sigma, U, V, hs, act_act]

/-- The transcript label can always be replaced by a finite integer. -/
theorem Run.productTP_fin (h : Run O R S) :
    ∃ (l : ℕ) (A B : Fin l → Matrix O H ℂ),
      ProductTP A B ∧ S = ∑ i, act (A i) (B i) R := by
  obtain ⟨I, f, A, B, hp, hs⟩ := h.productTP
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, A ∘ e, B ∘ e, ?_, ?_⟩
  · exact (e.sum_comp fun i => (A i ⊗ₖ B i)ᴴ * (A i ⊗ₖ B i)).trans hp
  · exact hs.trans (e.sum_comp fun i => act (A i) (B i) R).symm

end E17
