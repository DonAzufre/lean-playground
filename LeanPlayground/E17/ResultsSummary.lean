module

public import LeanPlayground.E17.Strict
public import LeanPlayground.E17.Bounds
public import LeanPlayground.E17.MergeEnvelope
public import LeanPlayground.E17.ExplicitConverse
public import LeanPlayground.E17.FourFinite
public import LeanPlayground.E17.RateOrder

/-! Quantitative bounds and strict comparisons for the operational rate. -/

@[expose] public noncomputable section
namespace E17
open Filter
open scoped Topology

theorem limit_gap : (2079:ℝ)/2066 < L := by
  have h := improved_lower (by decide : 4 ≤ 4)
  have hi := below_limit (by decide : 2 ≤ 4)
  norm_num at h hi
  linarith

theorem bounds :
    (0.5255045858 < LOCC 3 ∧ LOCC 3 < 0.667970000439) ∧
    (0.3546815935 < LOCC 4 ∧ LOCC 4 ≤ Real.log (10079402/2109375)/(4*Real.log 2)) ∧
    (∀ d : ℕ, 3 ≤ d → 1.0838687468 / (d-13/14) < LOCC d ∧
      LOCC d ≤ Real.log (1+2/d)/Real.log 2) ∧
    AntitoneOn LOCC (Set.Ici 2) ∧
    StrictMonoOn (fun d : ℕ => ((d:ℝ)-1) * LOCC d) (Set.Ici 2) ∧
    (∀ d : ℕ, 2 ≤ d →
      ((d:ℝ)-1) * LOCC d + 1 / (30 * ((d:ℝ)-1) * (1 + Real.log ((d:ℝ)-1))) < L) ∧
    1.0838687468 < L ∧ L ≤ 2/Real.log 2 ∧
    Tendsto (fun d : ℕ => (d:ℝ)*LOCC d) atTop (𝓝 L) := by
  refine ⟨⟨merged_lower.1, explicit_qutrit.1.trans_lt qutrit_threshold_lt⟩, ⟨merged_four, four_upper⟩,
    fun d hd => ⟨merged_envelope hd, ?_⟩,
    LOCC_antitone, LOCC_strict, fun _ hd => quantitative_gap hd, merged_lower.2, convergence.2.1, LOCC_convergence⟩
  have h : 2 ≤ d := by omega
  rw [LOCC_eq h]
  exact distill_upper d h

end E17
