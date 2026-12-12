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

/-- A zero diagonal after a filter forces the corresponding row of the
filtered input to vanish, by positive semidefiniteness. -/
theorem zero_row {H J : Type} [Fintype H] {R : Matrix H H ℂ}
    (hp : R.PosSemidef) (T : Matrix J H ℂ) (s : J) (he : (T * R * Tᴴ) s s = 0)
    (z : H) : (T * R) s z = 0 := by
  have hv : R *ᵥ (Tᴴ.col s) = 0 := by
    apply hp.dotProduct_mulVec_zero_iff.mp
    rw [Matrix.mul_assoc] at he
    change (∑ i, star (Tᴴ i s) * _) = 0
    simp only [Matrix.conjTranspose_apply, star_star]
    exact he
  have hz : (R * Tᴴ) z s = 0 := congrFun hv z
  have h := congrArg (star : ℂ → ℂ) hz
  rw [star_zero] at h
  change (R * Tᴴ)ᴴ s z = 0 at h
  rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hp.isHermitian.eq] at h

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

/-- A possibly unnormalised matrix with no Bell-test loss is proportional
to the Bell projector. This also covers zero-probability outcomes. -/
theorem bell_supported {O : Type} [Fintype O] [DecidableEq O] [Nonempty O]
    {S : Bi O} (hs : S.PosSemidef) (hf : (bellProj O * S).trace = S.trace) :
    S = S.trace • bellProj O := by
  let Q := 1 - bellProj O
  have hq : Q * Q = Q := by
    simp only [Q, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
      bellProj_mul_self, sub_self, sub_zero]
  have hz : (Qᴴ * S * Q).trace = 0 := by
    rw [(bellProj_compl_psd O).isHermitian.eq, Matrix.trace_mul_cycle, hq]
    rw [show Q = 1 - bellProj O from rfl, Matrix.sub_mul, Matrix.one_mul,
      Matrix.trace_sub, hf, sub_self]
  have hr := annihilate_of_trace_zero hs hz
  rw [show Q = 1 - bellProj O from rfl, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hr
  have hl := congrArg Matrix.conjTranspose hr
  rw [Matrix.conjTranspose_mul, hs.isHermitian.eq, (bellProj_psd O).isHermitian.eq] at hl
  calc
    S = bellProj O * S * bellProj O := by rw [← hl, ← hr]
    _ = S.trace • bellProj O := by rw [bellProj_rank_one, hf]

/-- In the two-level case every successful orientation has the same
amplitude. Off-target rows and columns vanish. -/
theorem bell_factor {S : Bi (Fin 2)} (hs : S.PosSemidef)
    (he : S.trace.re * 2 = overlap S) :
    ∃ t : ℂ, ∀ i j l m : Fin 2, S (i,j) (l,m) = if i=j ∧ l=m then t else 0 := by
  have hf : (bellProj (Fin 2) * S).trace = S.trace := by
    refine Complex.ext ?_ ?_
    · rw [bell_test, Fintype.card_fin, Nat.cast_ofNat, ← he, mul_div_cancel_right₀ _ (by norm_num)]
    · exact ((Complex.nonneg_iff.mp (test_nonneg (bellProj_psd _) hs)).2.symm).trans
        (Complex.nonneg_iff.mp hs.trace_nonneg).2
  have hP := bell_supported hs hf
  refine ⟨S.trace * (2:ℂ)⁻¹, fun i j l m => ?_⟩
  conv_lhs => rw [hP]
  by_cases h₁ : i=j <;> by_cases h₂ : l=m <;>
    simp [bellProj, Matrix.vecMulVec, bellVector, Complex.real_smul, h₁, h₂]

/-- Zero error against the Bell target determines the output matrix. -/
theorem testClose.eq_bell {O : Type} [Fintype O] [DecidableEq O] [Nonempty O]
    {S : Bi O} (h : testClose S (bellProj O) 0) (hs : S.PosSemidef) (ht : S.trace = 1) :
    S = bellProj O := by
  have hf : (bellProj O * S).trace = 1 := by
    have he := h (bellProj O) (bellProj_psd O) (bellProj_compl_psd O)
    rw [Matrix.mul_sub, bellProj_mul_self, Matrix.trace_sub, bellProj_trace,
      Complex.sub_re, abs_nonpos_iff, sub_eq_zero] at he
    exact Complex.ext he (Complex.nonneg_iff.mp (test_nonneg (bellProj_psd O) hs)).2.symm
  have hP := bell_supported hs (hf.trans ht.symm)
  rwa [ht, one_smul] at hP

end E17
