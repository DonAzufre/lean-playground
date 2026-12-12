module

public import LeanPlayground.E17.StrongConverse
public import LeanPlayground.E17.WeakResult
public import LeanPlayground.E17.SteerResult

/-! The current bounds, all stated for the same unassisted operational rate. -/

@[expose] public noncomputable section
namespace E17
open Filter
open scoped Topology

theorem qutrit_interval :
    (1:ℝ)/2 < 92/183 ∧ 92/183 ≤ LOCC 3 ∧
    LOCC 3 ≤ Real.log (81/8) / (5*Real.log 2) ∧
    Real.log (81/8) / (5*Real.log 2) < 167/250 := by
  rw [LOCC_eq (by decide : 2 ≤ 3)]
  exact ⟨by norm_num, (by norm_num : (92:ℝ)/183 = 2760/5490).trans_le three_lower,
    fourth_upper, fourth_interval.2⟩

theorem higher_interval {d : ℕ} (hd : 4 ≤ d) :
    (2079:ℝ)/2066 / (d-1) ≤ LOCC d ∧ LOCC d ≤ Real.log (1+2/d) / Real.log 2 := by
  rw [show (2079:ℝ)/2066 = 4158/4132 by norm_num]
  refine ⟨improved_lower hd, ?_⟩
  have h : 2 ≤ d := by omega
  rw [LOCC_eq h]
  exact distill_upper d h

/-- The elementary single-input rate is strictly suboptimal in every
dimension in the question. -/
theorem strict_all {d : ℕ} (hd : 3 ≤ d) : 1 / ((d:ℝ)-1) < LOCC d := by
  rcases hd.eq_or_lt with e | h
  · subst d
    norm_num
    exact three_strict
  have hp : 3 ≤ (d:ℝ) := by exact_mod_cast hd
  exact (div_lt_div_of_pos_right (by norm_num : (1:ℝ) < 2079/2066)
    (by linarith : 0 < (d:ℝ)-1)).trans_le (higher_interval h).1

theorem limit_interval :
    1 < (2079:ℝ)/2066 ∧ (2079:ℝ)/2066 ≤ L ∧ L ≤ 2/Real.log 2 ∧
    Tendsto (fun d : ℕ => (d:ℝ) * LOCC d) atTop (𝓝 L) := by
  rw [show (2079:ℝ)/2066 = 4158/4132 by norm_num]
  exact ⟨by norm_num, improved_convergence⟩

end E17
