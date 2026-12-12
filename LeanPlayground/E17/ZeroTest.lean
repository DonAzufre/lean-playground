module

public import LeanPlayground.E17.Fidelity

/-!
# Zero operational error against a Bell projector

A state passing the Bell test with certainty annihilates every column
of the complementary projector. Compressing to the rank-one range of
the Bell projector then identifies the state itself.
-/

@[expose] public noncomputable section
namespace E17
open Matrix
open scoped ComplexOrder

private theorem annihilate_of_trace_zero {H : Type} [Fintype H]
    {S Q : Matrix H H ℂ} (hs : S.PosSemidef) (ht : (Qᴴ * S * Q).trace = 0) :
    S * Q = 0 := by
  have hp := hs.conjTranspose_mul_mul_same Q
  have hz : ∀ i, (Qᴴ * S * Q) i i = 0 := by
    change ∑ i, (Qᴴ * S * Q) i i = 0 at ht
    rw [Finset.sum_eq_zero_iff_of_nonneg
      (f := fun i => (Qᴴ * S * Q) i i) (fun _ _ => hp.diag_nonneg)] at ht
    exact fun i => ht i (Finset.mem_univ i)
  ext i j
  have h : S *ᵥ (Q.col j) = 0 := by
    apply hs.dotProduct_mulVec_zero_iff.mp
    rw [Matrix.mul_assoc] at hz
    exact hz j
  exact congrFun h i

/-- Zero error against the Bell target determines the output matrix. -/
theorem testClose.eq_bell {O : Type} [Fintype O] [DecidableEq O] [Nonempty O]
    {S : Bi O} (h : testClose S (bellProj O) 0) (hs : S.PosSemidef) (ht : S.trace = 1) :
    S = bellProj O := by
  have hf : (bellProj O * S).trace = 1 := by
    have he := h (bellProj O) (bellProj_psd O) (bellProj_compl_psd O)
    rw [Matrix.mul_sub, bellProj_mul_self, Matrix.trace_sub, bellProj_trace,
      Complex.sub_re, abs_nonpos_iff, sub_eq_zero] at he
    exact Complex.ext he (Complex.nonneg_iff.mp (test_nonneg (bellProj_psd O) hs)).2.symm
  let Q := 1 - bellProj O
  have hq : Q * Q = Q := by
    simp only [Q, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
      bellProj_mul_self, sub_self, sub_zero]
  have hz : (Qᴴ * S * Q).trace = 0 := by
    rw [(bellProj_compl_psd O).isHermitian.eq, Matrix.trace_mul_cycle, hq]
    rw [show Q = 1 - bellProj O from rfl, Matrix.sub_mul, Matrix.one_mul,
      Matrix.trace_sub, ht, hf, sub_self]
  have hr := annihilate_of_trace_zero hs hz
  rw [show Q = 1 - bellProj O from rfl, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hr
  have hl := congrArg Matrix.conjTranspose hr
  rw [Matrix.conjTranspose_mul, hs.isHermitian.eq, (bellProj_psd O).isHermitian.eq] at hl
  calc
    S = bellProj O * S * bellProj O := by rw [← hl, ← hr]
    _ = bellProj O := by rw [bellProj_rank_one, hf, one_smul]

end E17
