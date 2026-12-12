module

public import LeanPlayground.E17.Basic

/-!
# Complete local instruments

Completeness is stable under conjugation and adjoining untouched local
registers. If Bob's instrument is chosen after learning Alice's outcome,
the sum of the output traces still equals the input trace.
-/

@[expose] public noncomputable section
namespace E17

open Matrix
open scoped Kronecker

/-- The Kraus effects sum to the identity on the input register. -/
def Complete {H J I : Type} [Fintype J] [Fintype I] [DecidableEq H]
    (A : I → Matrix J H ℂ) : Prop :=
  ∑ i, (A i)ᴴ * A i = 1

theorem complete_single {H J : Type} [Fintype J] [DecidableEq H] (M : Matrix J H ℂ) :
    Complete (fun _ : Unit => M) ↔ Mᴴ * M = 1 := by
  simp [Complete]

private theorem sum_kron_left {H K I : Type} [Fintype I]
    (A : I → Matrix H H ℂ) (B : Matrix K K ℂ) :
    (∑ i, A i ⊗ₖ B) = (∑ i, A i) ⊗ₖ B := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, Finset.sum_mul]

private theorem sum_kron_right {H K I : Type} [Fintype I]
    (A : Matrix H H ℂ) (B : I → Matrix K K ℂ) :
    (∑ i, A ⊗ₖ B i) = A ⊗ₖ (∑ i, B i) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, Finset.mul_sum]

variable {H J I : Type} [Fintype J] [Fintype I] [DecidableEq H]
    {A : I → Matrix J H ℂ}

theorem Complete.conj (ha : Complete A) :
    Complete (fun i => (A i).map (star : ℂ → ℂ)) := by
  unfold Complete at ha ⊢
  have h := congrArg Matrix.transpose ha
  simp only [Matrix.transpose_sum, Matrix.transpose_mul, Matrix.conjTranspose_transpose,
    Matrix.transpose_one] at h
  simpa only [← Matrix.transpose_conjTranspose, Matrix.conjTranspose_conjTranspose] using h

theorem Complete.parId (ha : Complete A) (K : Type) [Fintype K] [DecidableEq K] :
    Complete (fun i => Matrix.kronecker (A i) (1 : Matrix K K ℂ)) := by
  unfold Complete at ha ⊢
  simp only [Matrix.kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one, Matrix.one_mul, sum_kron_left, ha, Matrix.one_kronecker_one]

theorem Complete.idPar (ha : Complete A) (K : Type) [Fintype K] [DecidableEq K] :
    Complete (fun i => Matrix.kronecker (1 : Matrix K K ℂ) (A i)) := by
  unfold Complete at ha ⊢
  simp only [Matrix.kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one, Matrix.one_mul, sum_kron_right, ha, Matrix.one_kronecker_one]

/-- The second local instrument may depend on the first outcome. -/
theorem sum_trace_act {L : Type} [Fintype H] [Fintype L]
    {B : I → L → Matrix J H ℂ} (ha : Complete A) (hb : ∀ i, Complete (B i)) (R : Bi H) :
    (∑ i, ∑ j, (act (A i) (B i j) R).trace) = R.trace := by
  unfold Complete at ha hb
  simp only [act, Matrix.kronecker, Matrix.trace_mul_cycle (_ ⊗ₖ _) R,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.trace_sum, ← Matrix.sum_mul, sum_kron_right, hb, sum_kron_left, ha,
    Matrix.one_kronecker_one, Matrix.one_mul]

end E17
