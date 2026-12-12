module

public import LeanPlayground.E17.QuadInt
public import LeanPlayground.E17.QuadPower
public import LeanPlayground.E17.QuadTest
public import LeanPlayground.E17.QuadTrace
public import LeanPlayground.E17.CubeSupport
public import LeanPlayground.E17.EighthCut
public import LeanPlayground.E17.Separable

/-!
# Comparison of fourth moments by successive partial transposes

The local matrices at a step bound both signs of the preceding operator
after the same partial transpose. This implies a comparison on all tensor
powers tested on four replicas of an arbitrary vector. Different steps
may transpose different subsets of the replicas.
-/

@[expose] public noncomputable section
namespace E17
open Matrix
open scoped ComplexOrder

def FourLe (A B : QOp Qut) : Prop :=
  ∀ (n : ℕ) (v : word 3 n → ℂ),
  (star (quadVec v) ⬝ᵥ (fourPow A n *ᵥ (quadVec v))).re ≤
  (star (quadVec v) ⬝ᵥ (fourPow B n *ᵥ (quadVec v))).re

theorem FourLe.trans {A B C : QOp Qut} (hab : FourLe A B) (hbc : FourLe B C) :
    FourLe A C := fun n v => (hab n v).trans (hbc n v)

theorem FourLe.step {A B : QOp Qut} (s : Mask)
    (hm : (quadPT s B - quadPT s A).PosSemidef)
    (hp : (quadPT s B + quadPT s A).PosSemidef) : FourLe A B := by
  intro n v
  have h := (fourPow_bound hm hp n).1
  rw [fourPow_pt, fourPow_pt] at h
  exact quad_test _ _ s v h

def qScaled (d : ℕ) (A : IMat) : QOp Qut := (d:ℝ)⁻¹ • castQ A

theorem FourLe.checked (d : ℕ) (s : Mask) {A B : IMat}
    (hm : (castQ (iBoth s B A false)).PosSemidef)
    (hp : (castQ (iBoth s B A true)).PosSemidef) :
    FourLe (qScaled d A) (qScaled d B) := by
  apply FourLe.step s
  · have e : quadPT s (qScaled d B) - quadPT s (qScaled d A) =
        (d:ℝ)⁻¹ • castQ (iBoth s B A false) := by
      ext x y
      simp [quadPT, qScaled, castQ, iBoth, iPT, smul_sub]
    rw [e]
    exact hm.smul (by positivity : 0 ≤ (d:ℝ)⁻¹)
  · have e : quadPT s (qScaled d B) + quadPT s (qScaled d A) =
        (d:ℝ)⁻¹ • castQ (iBoth s B A true) := by
      ext x y
      simp [quadPT, qScaled, castQ, iBoth, iPT, smul_add]
    rw [e]
    exact hp.smul (by positivity : 0 ≤ (d:ℝ)⁻¹)

def iScale (c : ℕ) (A : IMat) : IMat := fun x y => (c:ℤ) * A x y

theorem qScaled_start {d : ℕ} (hd : 0 < d) (A : IMat) :
    qScaled d (iScale d A) = castQ A := by
  ext x y
  simp [qScaled, castQ, iScale, Complex.real_smul, hd.ne']

theorem qScaled_end (d t : ℕ) :
    qScaled d (iScale t iUnit) = ((t:ℝ)/d) • (1 : QOp Qut) := by
  ext x y
  simp [qScaled, castQ, iScale, iUnit, Matrix.one_apply, Complex.real_smul,
    apply_ite (Int.cast : ℤ → ℂ), div_eq_mul_inv, mul_comm]

theorem fourth_purity_of_chain {β : ℝ} (hb : 0 < β)
    (chain : FourLe (quadK eps) (β • (1 : QOp Qut)))
    (n : ℕ) (M : Matrix (word 3 n) (word 3 n) ℂ)
    (h : supported (copies 3 n) M) :
    (16/β)^n * eighth M ≤ (hs2 M)^4 := by
  obtain ⟨v, hv, he⟩ := cube_support n M h
  have h' := chain n v
  rw [fourPow_K, fourPow_one, quad_scale] at h'
  rw [he, hv, quad_trace]
  refine (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ (16/β)^n)).trans_eq ?_
  rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hb.ne', mul_pow _ (sqLen v),
    ← pow_mul, mul_comm n 4, pow_mul]
  norm_num

theorem fourth_estimate_of_chain {β : ℝ} (hb : 0 < β)
    (chain : FourLe (quadK eps) (β • (1 : QOp Qut))) (n : ℕ) :
    CutEstimate 4 (16/β) n := by
  apply estimate_of_pure (by positivity) (by decide) eighth (fourth_purity_of_chain hb chain n)
  intro J _ _ _ A
  exact eighth_cut A

theorem fourth_upper_of_chain {β : ℝ} (hb : 1 ≤ β)
    (chain : FourLe (quadK eps) (β • (1 : QOp Qut))) {ok : ℕ → ℕ → ℝ → Prop}
    (h : ∀ n k ε, ok n k ε → budgetBlock n k ε) :
    rate ok ≤ Real.log (81*β/16) / (5*Real.log 2) := by
  have hb' : 0 < β := by linarith
  have he : Real.log (81*β/16) = 4 * Real.log 3 - Real.log (16/β) := by
    rw [show 81*β/16 = 3^4/(16/β) by field_simp; ring,
      Real.log_div (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]
  have hx := rate_le_budget h (p := 4) (by decide) (by positivity)
    (fourth_estimate_of_chain hb' chain)
    (by push_cast; rw [← he]; exact Real.log_nonneg (by linarith))
  rw [he]
  norm_num at hx
  exact hx

end E17
