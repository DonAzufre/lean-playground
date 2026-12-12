module

public import LeanPlayground.E17.Fidelity
public import LeanPlayground.E17.BellTwirl

/-!
# Exact Bell error after a finite twirl

If the output has the Bell vector as an eigenvector with eigenvalue F,
subtracting F times the Bell projector leaves a positive matrix of trace
1−F. The original error is the difference of two positive matrices with
this same trace, so every binary test has error at most 1−F.
-/

@[expose] public noncomputable section
namespace E17

open Matrix
open scoped ComplexOrder

variable {H : Type} [Fintype H] [DecidableEq H] [Nonempty H]

private theorem residual {S : Bi H} (hs : S.PosSemidef) {f : ℝ}
    (he : S * bellProj H = f • bellProj H) : (S - f • bellProj H).PosSemidef := by
  have hp := (bellProj_psd H).isHermitian.eq
  have hl : bellProj H * S = f • bellProj H := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, star_trivial, hp,
      hs.isHermitian.eq] using congrArg Matrix.conjTranspose he
  have h := hs.mul_mul_conjTranspose_same (1 - bellProj H)
  rwa [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hp, Matrix.sub_mul, Matrix.one_mul,
    hl, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, he, Matrix.smul_mul, bellProj_mul_self,
    sub_self, sub_zero] at h

private theorem bell_diagonal {S : Bi H} (hs : S.PosSemidef) (ht : S.trace = 1)
    {f : ℝ} (hf : f ≤ 1) (he : S * bellProj H = f • bellProj H) :
    testClose S (bellProj H) (1-f) := by
  let U := S - f • bellProj H
  let V := (1-f) • bellProj H
  have hu : U.PosSemidef := residual hs he
  have hv : V.PosSemidef := (bellProj_psd H).smul (sub_nonneg.mpr hf)
  have tu : U.trace.re = 1-f := by
    simp only [U, Matrix.trace_sub, ht, Matrix.trace_smul, bellProj_trace, Complex.sub_re,
      Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one]
  have tv : V.trace.re = 1-f := by
    simp only [V, Matrix.trace_smul, bellProj_trace, Complex.smul_re, Complex.one_re,
      smul_eq_mul, mul_one]
  have eq : S - bellProj H = U - V := by
    unfold U V
    rw [sub_smul, one_smul]
    abel
  intro M hm hm'
  rw [eq, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  have bound {X : Bi H} (hx : X.PosSemidef) (tx : X.trace.re = 1-f) :
      0 ≤ (M*X).trace.re ∧ (M*X).trace.re ≤ 1-f :=
    ⟨(Complex.nonneg_iff.mp (test_nonneg hm hx)).1, (test_le_trace hm' hx).trans_eq tx⟩
  obtain ⟨hu₀,hu₁⟩ := bound hu tu
  obtain ⟨hv₀,hv₁⟩ := bound hv tv
  exact abs_le.mpr ⟨by linarith only [hu₀, hv₁], by linarith only [hv₀, hu₁]⟩

omit [Nonempty H] in
private theorem eigenvalue {R S : Bi H} (hr : R.PosSemidef)
    (he : S * bellProj H = bellProj H * R * bellProj H) :
    S * bellProj H = (bellProj H * R).trace.re • bellProj H := by
  have ht : (bellProj H * R).trace = ((bellProj H * R).trace.re : ℂ) := by
    exact Complex.ext rfl (Complex.nonneg_iff.mp (test_nonneg (bellProj_psd H) hr)).2.symm
  rw [he, bellProj_rank_one, ← Complex.coe_smul, ← ht]

/-- Twirling converts Bell infidelity into an operational error bound
without taking a square root. -/
theorem bellTwirl_close {k : ℕ} {R : Bi (Out k)} (hr : R.PosSemidef) (ht : R.trace = 1)
    (hs : (bellTwirl R).PosSemidef) (ht' : (bellTwirl R).trace = 1) :
    testClose (bellTwirl R) (bellProj (Out k)) (1 - overlap R / (2:ℝ)^k) := by
  have hf : (bellProj (Out k) * R).trace.re ≤ 1 := by
    simpa only [ht, Complex.one_re] using test_le_trace (bellProj_compl_psd (Out k)) hr
  have h := bell_diagonal hs ht' hf (eigenvalue hr (bellTwirl_mul R))
  simpa only [bell_test, Out, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using h

/-- Testing with the Bell projector attains the error bound exactly. -/
theorem bellTwirl_close_iff {k : ℕ} {R : Bi (Out k)} {δ : ℝ}
    (hr : R.PosSemidef) (ht : R.trace = 1)
    (hs : (bellTwirl R).PosSemidef) (ht' : (bellTwirl R).trace = 1) :
    testClose (bellTwirl R) (bellProj (Out k)) δ ↔ 1 - overlap R / (2:ℝ)^k ≤ δ := by
  constructor
  · intro h
    have he := h.bell_error
    rw [← bell_test, Matrix.trace_mul_comm, bellTwirl_mul, Matrix.trace_mul_cycle,
      bellProj_mul_self, bell_test] at he
    simpa only [Out, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using he
  · exact fun h M hm hm' => (bellTwirl_close hr ht hs ht' M hm hm').trans h

end E17
