module

public import LeanPlayground.E17.WedgePath
public import LeanPlayground.E17.RankOneBell
public import LeanPlayground.E17.Cube

/-!
# Proportional squared lengths on a one-copy slice

The two outer products in a Bell-valued wedge have equal squared
Frobenius norms. This gives a homogeneous identity for all pairs of
inputs. Local completeness makes the identity additive on either side.
-/

@[expose] public noncomputable section
namespace E17.Wedge
open Matrix
open RankOneBell (Small square equal_square)

variable {H K I J : Type} [Fintype H] [Fintype K] [Fintype I] [Fintype J]
    {C : Matrix H (Fin 3) ℂ} {D : Matrix K (Fin 3) ℂ}

def Fit (C : Matrix H (Fin 3) ℂ) (D : Matrix K (Fin 3) ℂ) : Prop :=
  Viable C D ∧ ∀ u v, sqLen (C *ᵥ u) * sqLen (D *ᵥ v) = sqLen (C *ᵥ v) * sqLen (D *ᵥ u)

theorem Fit.swap (h : Fit C D) : Fit D C :=
  ⟨h.1.swap, fun u v => by rw [mul_comm, h.2, mul_comm]⟩

private theorem sum_len [DecidableEq H] {A : I → Matrix J H ℂ} (ha : Complete A)
    (v : H → ℂ) : ∑ i, sqLen (A i *ᵥ v) = sqLen v := by
  unfold Complete at ha
  simp only [sqLen, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    ← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec, ha, Matrix.one_mulVec]

theorem Fit.left [DecidableEq H] {A : I → Matrix J H ℂ}
    (ha : Complete A) (hs : ∀ i, Fit (A i * C) D) : Fit C D := by
  refine ⟨Viable.left ha fun i => (hs i).1, fun u v => ?_⟩
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => (hs i).2 u v
  simpa only [← Matrix.mulVec_mulVec, ← Finset.sum_mul, sum_len ha] using h

theorem Fit.right [DecidableEq K] {B : I → Matrix J K ℂ}
    (hb : Complete B) (hs : ∀ i, Fit C (B i * D)) : Fit C D :=
  (Fit.left hb fun i => (hs i).swap).swap

private theorem len_two (x : Fin 2 → ℂ) : sqLen x = ‖x 0‖^2 + ‖x 1‖^2 := by
  simp [sqLen, dotProduct, Fin.sum_univ_two, Complex.conj_mul', ← Complex.ofReal_pow]

private theorem wedge_metric (x y r s : Fin 2 → ℂ) (t : ℂ)
    (h : ∀ i j, x i * s j - y i * r j = if i = j then t else 0) :
    sqLen x * sqLen s = sqLen y * sqLen r := by
  let M : Small := Matrix.of fun i j => x i * s j
  let N : Small := Matrix.of fun i j => -(y i * r j)
  have he : square M = square N := by
    apply equal_square
    · simp only [M, Matrix.of_apply]
      ring
    · simp only [N, Matrix.of_apply]
      ring
    · intro i j
      simp only [M, N, Matrix.of_apply, ← sub_eq_add_neg, h, ite_true]
  simp only [square, M, N, Matrix.of_apply, norm_neg, norm_mul, mul_pow] at he
  simp only [len_two]
  linear_combination he

theorem Fit.done {C D : Matrix (Fin 2) (Fin 3) ℂ}
    (h : ∀ u v : Fin 3 → ℂ, ∃ t : ℂ, ∀ i j,
      (C *ᵥ u) i * (D *ᵥ v) j - (C *ᵥ v) i * (D *ᵥ u) j = if i = j then t else 0) :
    Fit C D := by
  refine ⟨Viable.done h, fun u v => ?_⟩
  obtain ⟨t,ht⟩ := h u v
  exact wedge_metric _ _ _ _ t ht

end E17.Wedge
