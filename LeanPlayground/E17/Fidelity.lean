module

public import LeanPlayground.E17.Tensor
public import Mathlib.Tactic.Linarith

/-!
# Bell fidelity and operational trace distance

We describe closeness by the maximum probability difference over binary
measurements. The estimates below are independent of the output dimension.
-/

@[expose] public noncomputable section
namespace E17

open Matrix
open scoped ComplexOrder

theorem test_nonneg {K : Type} [Fintype K] [DecidableEq K]
    {M R : Matrix K K ℂ} (hm : M.PosSemidef) (hr : R.PosSemidef) :
    0 ≤ (M * R).trace := by
  let v : K × K → ℂ := fun u => if u.1 = u.2 then 1 else 0
  have h := (kron_psd hm hr.transpose).dotProduct_mulVec_nonneg v
  simpa [Matrix.trace, Matrix.mul_apply, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
    v, Matrix.kronecker, apply_ite (star : ℂ → ℂ), mul_ite, ite_mul] using h

theorem test_le_trace {K : Type} [Fintype K] [DecidableEq K]
    {M R : Matrix K K ℂ} (hm : (1-M).PosSemidef) (hr : R.PosSemidef) :
    (M * R).trace.re ≤ R.trace.re := by
  have h := (Complex.nonneg_iff.mp (test_nonneg hm hr)).1
  simpa [Matrix.sub_mul] using h

variable {H : Type} [Fintype H] [DecidableEq H]

def bellVector (H : Type) [DecidableEq H] : H × H → ℂ :=
  fun u => if u.1 = u.2 then 1 else 0

/-- The normalised rank-one projector onto the maximally entangled vector. -/
def bellProj (H : Type) [Fintype H] [DecidableEq H] : Bi H :=
  (Fintype.card H : ℝ)⁻¹ • vecMulVec (bellVector H) (star (bellVector H))

theorem bellProj_psd (H : Type) [Fintype H] [DecidableEq H] : (bellProj H).PosSemidef :=
  (Matrix.posSemidef_vecMulVec_self_star _).smul (inv_nonneg.mpr (Nat.cast_nonneg _ : 0 ≤ (_ : ℝ)))

theorem bell_test (R : Bi H) :
    (bellProj H * R).trace.re = overlap R / (Fintype.card H : ℝ) := by
  rw [Matrix.trace_mul_comm, bellProj, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re,
    smul_eq_mul, div_eq_mul_inv, mul_comm (overlap R)]
  simp [Matrix.mul_vecMulVec,
    Matrix.trace_vecMulVec, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, bellVector,
    overlap, mul_ite, apply_ite (star : ℂ → ℂ)]

theorem bellProj_rank_one (R : Bi H) :
    bellProj H * R * bellProj H = (bellProj H * R).trace • bellProj H := by
  simp only [bellProj, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul]
  rw [Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec]
  ext i j
  simp [Matrix.vecMulVec, Complex.real_smul, dotProduct, mul_comm, mul_left_comm, mul_assoc]

variable [Nonempty H]

theorem bellProj_trace (H : Type) [Fintype H] [DecidableEq H] [Nonempty H] :
    (bellProj H).trace = 1 := by
  have hn : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp [bellProj, Matrix.trace_smul, Matrix.trace_vecMulVec, dotProduct,
    Fintype.sum_prod_type, bellVector, mul_ite, Complex.real_smul, hn]

theorem bellProj_mul_self : bellProj H * bellProj H = bellProj H := by
  simpa only [Matrix.mul_one, bellProj_trace, one_smul] using bellProj_rank_one (H := H) 1

theorem bellProj_compl_psd (H : Type) [Fintype H] [DecidableEq H] [Nonempty H] :
    (1 - bellProj H).PosSemidef := by
  have h := Matrix.posSemidef_self_mul_conjTranspose (1 - bellProj H)
  simpa only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    (bellProj_psd H).isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.one_mul, Matrix.mul_one, bellProj_mul_self, sub_self, sub_zero] using h

theorem overlap_bounds {R : Bi H} (hr : R.PosSemidef) :
    0 ≤ overlap R ∧ overlap R ≤ (Fintype.card H : ℝ) * R.trace.re := by
  have hd : 0 < (Fintype.card H : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h₀ := (Complex.nonneg_iff.mp (test_nonneg (bellProj_psd H) hr)).1
  have h₁ := test_le_trace (bellProj_compl_psd H) hr
  rw [bell_test, le_div_iff₀ hd, zero_mul] at h₀
  rw [bell_test, div_le_iff₀ hd, mul_comm] at h₁
  exact ⟨h₀, h₁⟩


omit [Nonempty H] in
/-- A quadratic estimate from the effect tested against two positive matrices.
Here Q is the complement of P. -/
private theorem quadratic {M R P : Bi H} (hm : M.PosSemidef) (hr : R.PosSemidef)
    (hp : P.IsHermitian) (t : ℝ) :
    2 * t * ((M * R).trace.re - (M * (P * R * P)).trace.re) ≤
      t ^ 2 * ((M * R).trace.re + (M * (P * R * P)).trace.re) +
      2 * (M * ((1-P) * R * (1-P))).trace.re := by
  have pos (X : Bi H) := (Complex.nonneg_iff.mp <|
    test_nonneg hm (hr.mul_mul_conjTranspose_same X)).1
  have h₁ := pos (t • (1 : Bi H) - (1-P))
  have h₂ := pos (t • P - (1-P))
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial, hp.eq,
    Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, Complex.smul_re,
    smul_eq_mul, Complex.sub_re] at h₁ h₂ ⊢
  linarith only [h₁, h₂]

private theorem bell_upper {M R : Bi H} (hm : M.PosSemidef) (hm' : (1-M).PosSemidef)
    (hr : R.PosSemidef) (htr : R.trace = 1) :
    (M * R).trace.re - (M * bellProj H).trace.re ≤
      2 * Real.sqrt (1 - overlap R / (Fintype.card H : ℝ)) := by
  let P := bellProj H
  let Q := 1 - P
  let a := (M * R).trace.re
  let b := (M * P).trace.re
  let c := (P * R).trace.re
  let v := (M * (P * R * P)).trace.re
  let d := (M * (Q * R * Q)).trace.re
  have hp : P.PosSemidef := bellProj_psd H
  have hq : Q.PosSemidef := bellProj_compl_psd H
  have ha : a ≤ 1 := by simpa only [htr, Complex.one_re] using test_le_trace hm' hr
  have hb : b ≤ 1 := by
    simpa only [P, bellProj_trace, Complex.one_re] using test_le_trace hm' (bellProj_psd H)
  have hc : c ≤ 1 := by simpa only [htr, Complex.one_re] using test_le_trace hq hr
  have hv : v ≤ b := by
    have h₀ : 0 ≤ b := (Complex.nonneg_iff.mp (test_nonneg hm hp)).1
    have him : (P * R).trace.im = 0 := (Complex.nonneg_iff.mp (test_nonneg hp hr)).2.symm
    have he : v = c * b := by
      dsimp only [v, c, b, P] at him ⊢
      rw [bellProj_rank_one, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        Complex.mul_re, him, zero_mul, sub_zero]
    exact he.trans_le (mul_le_of_le_one_left h₀ hc)
  have hd : d ≤ 1 - c := by
    have hps := hr.mul_mul_conjTranspose_same Q
    rw [hq.isHermitian.eq] at hps
    have ht : Q * Q = Q := by
      simp only [Q, P, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
        bellProj_mul_self, sub_self, sub_zero]
    have ht' : (Q * R * Q).trace = 1 - (P * R).trace := by
      rw [Matrix.trace_mul_cycle, ht]
      simp only [Q, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, htr]
    exact (test_le_trace hm' hps).trans_eq (by rw [ht', Complex.sub_re, Complex.one_re])
  let t := (a-v)/2
  have hquad : 2*t*(a-v) ≤ t^2*(a+v) + 2*d :=
    quadratic hm hr hp.isHermitian t
  have hs : t^2*(a+v) ≤ t^2*2 := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have hs' : (a-v)^2 ≤ 4 * (1-c) := by
    dsimp only [t] at hs hquad
    linarith only [hs, hquad, hd]
  rw [← bell_test]
  change a - b ≤ 2 * Real.sqrt (1-c)
  apply (sub_le_sub_left hv a).trans
  nlinarith only [hs', Real.mul_self_sqrt (sub_nonneg.mpr hc), Real.sqrt_nonneg (1-c)]


/-- A uniform bound on the real probability difference for every two-outcome
measurement. On states this is the operational trace distance bound. -/
def testClose (R S : Bi H) (δ : ℝ) : Prop :=
  ∀ M : Bi H, M.PosSemidef → (1-M).PosSemidef → |(M * (R-S)).trace.re| ≤ δ

/-- A Bell overlap of F guarantees operational distance at most 2√(1−F).
The bound is uniform in the dimension and suffices for vanishing errors. -/
theorem testClose_bell {R : Bi H} (hr : R.PosSemidef) (htr : R.trace = 1) :
    testClose R (bellProj H) (2 * Real.sqrt (1 - overlap R / (Fintype.card H : ℝ))) := by
  intro M hm hm'
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  refine abs_le.mpr ⟨?_, bell_upper hm hm' hr htr⟩
  have h := bell_upper hm' (by simpa using hm) hr htr
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, htr,
      Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, bellProj_trace,
      Complex.sub_re, Complex.sub_re] at h
  linarith

/-- Testing with the Bell projector itself gives the reverse comparison. -/
theorem testClose.bell_error {R : Bi H} {δ : ℝ} (h : testClose R (bellProj H) δ) :
    1 - overlap R / (Fintype.card H : ℝ) ≤ δ := by
  have h' := h (bellProj H) (bellProj_psd H) (bellProj_compl_psd H)
  rw [Matrix.mul_sub, bellProj_mul_self, Matrix.trace_sub, bellProj_trace, Complex.sub_re,
    Complex.one_re, bell_test, abs_sub_comm] at h'
  exact (le_abs_self _).trans h'

end E17
