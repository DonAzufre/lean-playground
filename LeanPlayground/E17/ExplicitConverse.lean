module

public import LeanPlayground.E17.PoincareSharp
public import LeanPlayground.E17.RefineNumbers
public import LeanPlayground.E17.RefineSpeed
public import LeanPlayground.E17.RefineSweep
public import LeanPlayground.E17.RefinedConverse
public import LeanPlayground.E17.FixedError

/-!
# An explicit qutrit converse

At 1025 replicas, 2^24 powers of the forward-reverse sweep suffice.
This fixes a numerical exponential base independently of both the
block length and the protocol. All finite-length estimates also hold
for arbitrary complete product Kraus families.
-/
@[expose] public noncomputable section
namespace E17
namespace Refine

theorem explicit_decay {n : ℕ} (v : word 3 n → ℂ) (hv : sqLen v = 1) (hs : small v) :
    test pairOp v ≤ saving^n := by
  have hm := speed (sweep_gap (by decide : 2^10 ≤ 1024) sharp_star) sweep_count
  have h := decay_mixer_at (2^10) 24 hm v hv hs
  have hu := amplify_test 10 v hv
  have hb : 0 < saving := by norm_num [saving]
  apply le_of_pow_le_pow_left₀ (by decide : (2^10 : ℕ) * (2 * 2^24) ≠ 0) (by positivity)
  rw [← pow_mul saving, mul_comm n, pow_mul saving, pow_mul]
  have hc : 0 ≤ ((((2^10:ℕ):ℝ)+2)^6+1) * (17/18:ℝ)^((2^10:ℕ)+1) := by positivity
  exact (pow_le_pow_left₀ (Even.pow_nonneg (by decide : Even (2^10 : ℕ)) _)
    hu _).trans (h.trans (pow_le_pow_left₀ hc aggregate_cost n))

def base : ℝ := Real.exp (Real.log (saving * (81/8)) / 5)

theorem base_eq : base^5 * 8 = saving * 3^4 := by
  rw [base, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (5:ℝ) ≠ 0),
    Real.exp_log (by norm_num [saving])]
  ring

theorem base_ge : 27/17 ≤ base := by
  apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (Real.exp_pos _).le
  change (27/17:ℝ)^5 ≤ base^5
  have h := base_eq
  unfold saving at h
  linarith only [h]

theorem explicit_budget {n k : ℕ} {s : ℝ} (h : TwoTraces (copies 3 n) k s) :
    s ≤ 4 * base^n := by
  refine budget_aux base_ge base_eq ?_ h
  intro m v hv
  exact extend_bound (saving^m) (pow_nonneg (by norm_num [saving]) _) explicit_decay v hv

end Refine

open Refine

def qutritThreshold : ℝ := Real.log Refine.base / Real.log 2

theorem qutrit_threshold_lt : qutritThreshold < 0.667970000439 :=
  rate_decimal (Real.exp_pos _) base_eq

theorem explicit_qutrit :
    LOCC 3 ≤ qutritThreshold ∧ fixedRate sepBlock ≤ qutritThreshold := by
  rw [LOCC_eq (by decide : 2 ≤ 3)]
  exact ⟨(Refine.rate_bound (ok := block 3) (fun _ _ _ h => h.budget)
    base_ge explicit_budget).1, (Refine.rate_bound sep_budget base_ge explicit_budget).2⟩

theorem explicit_sep_score {n k : ℕ} {s : ℝ} (h : SepScore n k s) :
    s ≤ Refine.base^n :=
  h.bound_of_budget (Real.exp_pos _) (by norm_num : (1:ℝ) ≤ 4) explicit_budget

theorem length_qutrit : LengthBound 3 qutritThreshold :=
  LengthBound.of_sep_bound (Real.exp_pos _) explicit_sep_score

theorem Run.explicit_bell_bound {n k : ℕ} {S : Bi (Out k)} (h : Run (Out k) (copies 3 n) S) :
    (bellProj (Out k) * S).trace.re ≤ Refine.base^n / (2:ℝ)^k := by
  rw [bell_test]
  simp only [Out, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (explicit_sep_score h.toSepScore) (by positivity)

end E17
