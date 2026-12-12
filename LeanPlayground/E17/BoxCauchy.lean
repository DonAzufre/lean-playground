module

public import LeanPlayground.E17.BoxBasic

/-! # Controlling a coherent sum of local filters -/

@[expose] public noncomputable section
namespace E17.Box
open Matrix
open scoped ComplexOrder

/-- Testing a coherent sum of filters costs at most the number of terms
times the sum of their individual scores. The test can be any positive
operator. -/
theorem score_sum {H J I : Type} [Fintype H] [DecidableEq H] [Fintype J] [Fintype I]
    {R : Bi H} (hr : R.PosSemidef) {E : Bi J} (he : E.PosSemidef)
    (A : I → Matrix J H ℂ) (B : Matrix J H ℂ) :
    (E * act (∑ i, A i) B R).trace.re ≤
      (Fintype.card I : ℝ) * ∑ i, (E * act (A i) B R).trace.re := by
  classical
  let M := fun i => Matrix.kronecker (A i) B
  let q := fun i j => (E * (M i * R * (M j)ᴴ)).trace.re
  have hpair (i j : I) : q i j + q j i ≤ q i i + q j j := by
    have h := (Complex.nonneg_iff.mp
      (test_nonneg he (hr.mul_mul_conjTranspose_same (M i - M j)))).1
    simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.trace_sub, Complex.sub_re] at h
    unfold q
    linarith only [h]
  have hsum : (∑ i, ∑ j, (q i j + q j i)) ≤ (∑ i, ∑ j, (q i i + q j j)) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
  have hcomm : (∑ i, ∑ j, q j i) = ∑ i, ∑ j, q i j := Finset.sum_comm
  simp only [Finset.sum_add_distrib, hcomm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  have hM : Matrix.kronecker (∑ i, A i) B = ∑ i, M i := by
    ext x y
    simp only [M, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  have heq : (E * act (∑ i, A i) B R).trace.re = ∑ i, ∑ j, q i j := by
    rw [act, hM, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul]
    simp only [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, q]
  rw [heq]
  change _ ≤ (Fintype.card I : ℝ) * ∑ i, q i i
  linarith only [hsum]

end E17.Box
