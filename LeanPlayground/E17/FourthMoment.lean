module

public import LeanPlayground.E17.Gram.Chain

/-!
# Qutrit distillation via four replicas

The local comparison chain is certified by 12 integer Gram identities.
These are checked in the Lean kernel and require no external solver.
-/

@[expose] public noncomputable section
namespace E17
open Filter

/-- A fourth reduced moment inequality on the full tensor-power support. -/
theorem fourth_purity (n : ℕ) (M : Matrix (word 3 n) (word 3 n) ℂ)
    (h : supported (copies 3 n) M) :
    (8:ℝ)^n * eighth M ≤ (hs2 M)^4 := by
  have he := fourth_purity_of_chain (by norm_num : (0:ℝ) < 2) FourCert.chain n M h
  norm_num at he
  exact he

theorem fourth_estimate (n : ℕ) : CutEstimate 4 8 n := by
  rw [show (8:ℝ) = 16 / 2 by norm_num]
  exact @fourth_estimate_of_chain 2 (by norm_num) FourCert.chain n

theorem fourth_upper : D 3 ≤ Real.log (81/8) / (5*Real.log 2) := by
  have he := fourth_upper_of_chain (ok := block 3) (by norm_num : (1:ℝ) ≤ 2)
    FourCert.chain (fun _ _ _ h => h.budget)
  norm_num at he
  exact he

theorem sep_fourth_upper : rate sepBlock ≤ Real.log (81/8) / (5*Real.log 2) := by
  have he := fourth_upper_of_chain (by norm_num : (1:ℝ) ≤ 2) FourCert.chain sep_budget
  norm_num at he
  exact he

/-- The same upper bound for separable operations with a prescribed output size. -/
theorem sep_fixed_upper : fixedRate sepBlock ≤ Real.log (81/8) / (5*Real.log 2) := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h81 := Real.log_pos (by norm_num : (1:ℝ) < 81/8)
  apply csSup_le (s := insert 0 {r : ℝ | 0 ≤ r ∧ ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop, sepBlock n ⌊r*n⌋₊ δ}) ⟨0, Set.mem_insert _ _⟩
  rintro r (rfl | ⟨_, h⟩)
  · positivity
  by_contra! hn
  obtain ⟨x, hx, hx'⟩ := exists_between hn
  have ha : Achievable budgetBlock x := by
    refine ⟨(by positivity : 0 ≤ Real.log (81/8) / (5*Real.log 2)).trans hx.le, fun δ hδ => ?_⟩
    have hg : Tendsto (fun n : ℕ => (r - x) * (n:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hx')
    filter_upwards [hg.eventually (eventually_ge_atTop 1), h δ hδ] with n h1 h2'
    refine ⟨⌊r*n⌋₊, ?_, sep_budget _ _ _ h2'⟩
    linarith only [h1, Nat.sub_one_lt_floor (r * n)]
  have he := budget_upper ha (p := 4) (by decide) (by norm_num) fourth_estimate
  rw [show Real.log (81/8) = 4*Real.log 3 - Real.log 8 by
    rw [Real.log_div (by norm_num) (by norm_num), show (81:ℝ) = 3^4 by norm_num,
      Real.log_pow, Nat.cast_ofNat]] at hx
  norm_num at he
  exact hx.not_ge he

theorem fourth_strict :
    Real.log (81/8) / (5*Real.log 2) < Real.log (27/4) / (4*Real.log 2) := by
  have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hx := Real.log_lt_log (by norm_num : (0:ℝ) < (81/8)^4)
    (by norm_num : ((81:ℝ)/8)^4 < (27/4)^5)
  rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hx
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_right hx h]

/-- Only the upper bound itself is trapped in this short interval. -/
theorem fourth_interval :
    (2:ℝ)/3 < Real.log (81/8) / (5*Real.log 2) ∧
    Real.log (81/8) / (5*Real.log 2) < 167/250 := by
  have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have a := Real.log_lt_log (by norm_num : (0:ℝ) < 2^10)
    (by norm_num : (2:ℝ)^10 < (81/8)^3)
  have b := Real.log_lt_log (by norm_num : (0:ℝ) < (81/8)^50)
    (by norm_num : ((81:ℝ)/8)^50 < 2^167)
  simp only [Real.log_pow, Nat.cast_ofNat] at a b
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith only [a]
  · rw [div_lt_iff₀ (by positivity)]
    linarith only [b]

theorem qutrit_fourth :
    1/2 ≤ LOCC 3 ∧ LOCC 3 ≤ Real.log (81/8) / (5*Real.log 2) ∧
    Real.log (81/8) / (5*Real.log 2) < 167/250 := by
  rw [LOCC_eq (by decide : 2 ≤ 3)]
  exact ⟨distill_three.1, fourth_upper, fourth_interval.2⟩

end E17
