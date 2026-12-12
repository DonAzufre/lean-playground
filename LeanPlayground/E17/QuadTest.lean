module

public import LeanPlayground.E17.Quad

/-! Product tests for four replicas. Transposing any subset of the
replicas amounts to conjugating the corresponding factors of the test. -/

@[expose] public noncomputable section
namespace E17
open Matrix
open scoped ComplexOrder

variable {H : Type}

private def masked (b : Bool) (z : ℂ) : ℂ := if b then star z else z

private def maskedVec (s : Mask) (v : H → ℂ) (x : Four H) : ℂ :=
  masked s.1 (v x.1) * masked s.2.1 (v x.2.1) *
    masked s.2.2.1 (v x.2.2.1) * masked s.2.2.2 (v x.2.2.2)

private theorem masked_pair (b : Bool) (v : H → ℂ) (x y : H) :
    star (masked b (v x)) * masked b (v y) =
      star (v (if b then y else x)) * v (if b then x else y) := by
  cases b <;> simp [masked, mul_comm]

private def exchange (H : Type) (s : Mask) : Four H × Four H ≃ Four H × Four H where
  toFun a := (pick4 s a.1 a.2, pick4 s a.2 a.1)
  invFun a := (pick4 s a.1 a.2, pick4 s a.2 a.1)
  left_inv := by
    intro a
    simp +contextual [pick4]
  right_inv := by
    intro a
    simp +contextual [pick4]

private theorem quad_term (P : QOp H) (s : Mask) (v : H → ℂ) (x y : Four H) :
    star (maskedVec s v x) * (quadPT s P x y * maskedVec s v y) =
      star (quadVec v (pick4 s x y)) * (P (pick4 s x y) (pick4 s y x) * quadVec v (pick4 s y x)) := by
  calc
    _ = P (pick4 s x y) (pick4 s y x) *
      (star (masked s.1 (v x.1)) * masked s.1 (v y.1)) *
      (star (masked s.2.1 (v x.2.1)) * masked s.2.1 (v y.2.1)) *
      (star (masked s.2.2.1 (v x.2.2.1)) * masked s.2.2.1 (v y.2.2.1)) *
      (star (masked s.2.2.2 (v x.2.2.2)) * masked s.2.2.2 (v y.2.2.2)) := by
      simp only [quadPT, Matrix.of_apply, maskedVec, star_mul]
      ring
    _ = _ := by
      simp only [masked_pair, quadVec, pick4, star_mul]
      ring

variable [Fintype H]

private theorem quad_expectation (P : QOp H) (s : Mask) (v : H → ℂ) :
    star (maskedVec s v) ⬝ᵥ (quadPT s P *ᵥ maskedVec s v) =
      star (quadVec v) ⬝ᵥ (P *ᵥ quadVec v) := by
  let f (x : Four H × Four H) :=
    star (quadVec v x.1) * (P x.1 x.2 * quadVec v x.2)
  calc
    _ = ∑ x, f (exchange H s x) := by
      rw [Fintype.sum_prod_type]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => quad_term P s v x y
    _ = _ := by
      rw [(exchange H s).sum_comp, Fintype.sum_prod_type]
      simp only [f, dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]

theorem quad_test {H : Type} [Fintype H] [DecidableEq H] (A B : QOp H) (s : Mask)
    (v : H → ℂ) (h : (quadPT s A - quadPT s B).PosSemidef) :
    (star (quadVec v) ⬝ᵥ (B *ᵥ (quadVec v))).re ≤
      (star (quadVec v) ⬝ᵥ (A *ᵥ (quadVec v))).re := by
  have hh := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg (maskedVec s v))).1
  rw [Matrix.sub_mulVec, dotProduct_sub, quad_expectation, quad_expectation, Complex.sub_re] at hh
  exact sub_nonneg.mp hh

private theorem quad_length (v : H → ℂ) :
    (star (quadVec v) ⬝ᵥ quadVec v).re = sqLen v ^ 4 := by
  have eq : star (quadVec v) ⬝ᵥ quadVec v = (star v ⬝ᵥ v) ^ 4 := by
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, pow_succ, pow_zero, one_mul]
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    simp only [quadVec, star_mul]
    ring
  have er : (sqLen v : ℂ) = star v ⬝ᵥ v := by
    refine Complex.ext rfl ?_
    exact (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg v)).2
  rw [eq, ← er, ← Complex.ofReal_pow, Complex.ofReal_re]

theorem quad_scale {H : Type} [Fintype H] [DecidableEq H] (v : H → ℂ) (c : ℝ) :
    (star (quadVec v) ⬝ᵥ ((c • (1 : QOp H)) *ᵥ (quadVec v))).re = c * (sqLen v)^4 := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, Complex.smul_re,
    smul_eq_mul, quad_length]

end E17
