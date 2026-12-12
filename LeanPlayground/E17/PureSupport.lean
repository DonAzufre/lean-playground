module

public import LeanPlayground.E17.Output
public import LeanPlayground.E17.ZeroTest

/-!
# Exact Bell extraction on the full input support

If a filter row has zero probability on the input, it also has zero
probability on a pure state in the input range. This implication survives
each outcome and the sum over all transcripts. In particular the same
protocol can be replayed on the pure input with zero Bell loss.
-/

@[expose] public noncomputable section
namespace E17
open Matrix
open scoped ComplexOrder

variable {H J O : Type} [Fintype H] [Fintype J] [Fintype O]
    {R P : Bi H} {w v : H × H → ℂ}

/-- A zero-probability row test for `R` is also zero for `P`. -/
def SupportLE (P R : Bi H) : Prop :=
  ∀ {L : Type} (K : Matrix L (H × H) ℂ) (i : L),
    (K * R * Kᴴ) i i = 0 → (K * P * Kᴴ) i i = 0

theorem SupportLE.pure (hp : R.PosSemidef) (hw : R *ᵥ v = w) :
    SupportLE (vecMulVec w (star w)) R := by
  intro L K i he
  have hz : (K *ᵥ w) i = 0 := by
    rw [← hw, Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct, zero_row hp K i he]
  simp [Matrix.mul_vecMulVec, Matrix.mul_apply, Matrix.vecMulVec_apply, hz]

theorem SupportLE.act (hs : SupportLE P R) (A B : Matrix J H ℂ) :
    SupportLE (act A B P) (act A B R) := by
  intro L K i he
  have h := @hs L (K * Matrix.kronecker A B) i
  simpa only [E17.act, Matrix.conjTranspose_mul, Matrix.mul_assoc] using
    h (by simpa only [E17.act, Matrix.conjTranspose_mul, Matrix.mul_assoc] using he)

theorem SupportLE.sum {I : Type} [Fintype I] {P R : I → Bi H}
    (hp : ∀ i, (R i).PosSemidef) (hs : ∀ i, SupportLE (P i) (R i)) :
    SupportLE (∑ i, P i) (∑ i, R i) := by
  intro L K i he
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply] at he ⊢
  have hn (j : I) : 0 ≤ (K * R j * Kᴴ) i i :=
    ((hp j).mul_mul_conjTranspose_same K).diag_nonneg
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)] at he
  exact Finset.sum_eq_zero fun j hj => hs j K i (he j hj)

theorem SupportLE.exact_bell {T S : Bi (Fin 2)} (h : SupportLE T S)
    (hp : S.PosSemidef) (he : S.trace.re * 2 = overlap S) :
    T.trace.re * 2 = overlap T := by
  let Q := 1 - bellProj (Fin 2)
  have hf : (bellProj (Fin 2) * S).trace = S.trace := by
    refine Complex.ext ?_ ?_
    · rw [bell_test, Fintype.card_fin, Nat.cast_ofNat, ← he, mul_div_cancel_right₀ _ (by norm_num)]
    · exact ((Complex.nonneg_iff.mp (test_nonneg (bellProj_psd _) hp)).2.symm).trans
        (Complex.nonneg_iff.mp hp.trace_nonneg).2
  have hz : Q * S = 0 := by
    conv_lhs => rw [bell_supported hp hf]
    simp [Q, Matrix.sub_mul, bellProj_mul_self]
  have ht : (Q * T * Qᴴ).trace = 0 :=
    Finset.sum_eq_zero fun i _ => h Q i (by rw [hz, Matrix.zero_mul, Matrix.zero_apply])
  have hq : Q * Q = Q := by
    simp [Q, Matrix.sub_mul, Matrix.mul_sub, bellProj_mul_self]
  rw [(bellProj_compl_psd _).isHermitian.eq, Matrix.trace_mul_cycle, hq] at ht
  have hr := congrArg Complex.re ht
  rw [show Q = 1 - bellProj _ from rfl, Matrix.sub_mul, Matrix.one_mul,
    Matrix.trace_sub, Complex.sub_re, bell_test, Fintype.card_fin, Nat.cast_ofNat,
    Complex.zero_re, sub_eq_zero, eq_div_iff (by norm_num)] at hr
  exact hr

variable [DecidableEq H] [DecidableEq J] [DecidableEq O] {S : Bi O}

/-- Replay all branches of a finite protocol on an input supported by the original one. -/
theorem Run.replay (h : Run O R S) (hp : R.PosSemidef) (hs : SupportLE P R) :
    ∃ T, Run O P T ∧ SupportLE T S := by
  induction h with
  | done R e => exact ⟨_, .done P e, hs.act _ _⟩
  | @round H J I L _ _ _ _ _ _ R A B S ha hb next ih =>
    have hp' (i : I) (j : L) : (act (A i) (B i j) R).PosSemidef :=
      hp.mul_mul_conjTranspose_same (Matrix.kronecker _ _)
    choose T ht hs' using fun i j => ih i j (hp' i j) (hs.act _ _)
    have hn (i : I) (j : L) := (next i j).psd (hp' i j)
    refine ⟨_, .round ha hb ht, SupportLE.sum ?_ fun i => SupportLE.sum (hn i) (hs' i)⟩
    exact fun i => Matrix.posSemidef_sum _ fun j _ => hn i j

variable {S : Bi (Fin 2)}

/-- Exact Bell extraction depends only on the support of the input. -/
theorem Run.exact_of_support (h : Run (Fin 2) R S) (hp : R.PosSemidef)
    (he : S.trace.re * 2 = overlap S) (hs : SupportLE P R) :
    ∃ T, Run (Fin 2) P T ∧ T.trace.re * 2 = overlap T := by
  obtain ⟨T, ht, hs'⟩ := h.replay hp hs
  exact ⟨T, ht, hs'.exact_bell (h.psd hp) he⟩

theorem Run.pure_of_mulVec (h : Run (Fin 2) R S) (hp : R.PosSemidef)
    (he : S.trace.re * 2 = overlap S) (hw : R *ᵥ v = w) :
    ∃ T, Run (Fin 2) (vecMulVec w (star w)) T ∧ T.trace.re * 2 = overlap T := by
  exact h.exact_of_support hp he (SupportLE.pure hp hw)

theorem Run.pure_of_eigen (h : Run (Fin 2) R S) (hp : R.PosSemidef)
    (he : S.trace.re * 2 = overlap S) {c : ℂ} (hc : c ≠ 0) (hw : R *ᵥ w = c • w) :
    ∃ T, Run (Fin 2) (vecMulVec w (star w)) T ∧ T.trace.re * 2 = overlap T := by
  apply h.pure_of_mulVec hp he (v := c⁻¹ • w)
  rw [Matrix.mulVec_smul, hw, inv_smul_smul₀ hc]

omit [DecidableEq H] in
theorem Run.pure_of_act {A B : Matrix J H ℂ} (h : Run (Fin 2) (act A B R) S)
    (hp : R.PosSemidef) (he : S.trace.re * 2 = overlap S) (hw : R *ᵥ v = w) :
    ∃ T, Run (Fin 2) (act A B (vecMulVec w (star w))) T ∧ T.trace.re * 2 = overlap T := by
  have hp' : (act A B R).PosSemidef := hp.mul_mul_conjTranspose_same (Matrix.kronecker _ _)
  exact h.exact_of_support hp' he (SupportLE.act (SupportLE.pure hp hw) A B)

omit [DecidableEq H] in
theorem Run.pure_of_act_eigen {A B : Matrix J H ℂ} (h : Run (Fin 2) (act A B R) S)
    (hp : R.PosSemidef) (he : S.trace.re * 2 = overlap S) {c : ℂ} (hc : c ≠ 0)
    (hw : R *ᵥ w = c • w) :
    ∃ T, Run (Fin 2) (act A B (vecMulVec w (star w))) T ∧ T.trace.re * 2 = overlap T := by
  apply h.pure_of_act hp he (v := c⁻¹ • w)
  rw [Matrix.mulVec_smul, hw, inv_smul_smul₀ hc]

end E17
