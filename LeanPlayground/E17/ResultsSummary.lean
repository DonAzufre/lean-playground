module

public import LeanPlayground.E17.Strict
public import LeanPlayground.E17.Bounds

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
    ((92:ℝ)/183 ≤ LOCC 3 ∧ LOCC 3 ≤ Real.log (81/8)/(5*Real.log 2)) ∧
    (∀ d : ℕ, 4 ≤ d → (2079:ℝ)/2066 / (d-1) ≤ LOCC d ∧
      LOCC d ≤ Real.log (1+2/d)/Real.log 2) ∧
    StrictMonoOn (fun d : ℕ => ((d:ℝ)-1) * LOCC d) (Set.Ici 2) ∧
    (2079:ℝ)/2066 < L ∧ L ≤ 2/Real.log 2 ∧
    Tendsto (fun d : ℕ => (d:ℝ)*LOCC d) atTop (𝓝 L) :=
  ⟨⟨qutrit_interval.2.1, qutrit_interval.2.2.1⟩, fun _ hd => higher_interval hd,
    LOCC_strict, limit_gap, convergence.2.1, LOCC_convergence⟩

end E17
