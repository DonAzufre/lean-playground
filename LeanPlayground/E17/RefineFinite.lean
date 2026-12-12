module

public import LeanPlayground.E17.RefineRate
public import LeanPlayground.E17.StrongConverse

/-! # A uniform finite-length converse for separable channels -/

@[expose] public noncomputable section
namespace E17.Refine

/-- Repetition eliminates the prefactor at every block length. -/
theorem finite_of_improved (hi : Improved) :
    ∃ a : ℝ, 27/17 ≤ a ∧ a^5 < 81/8 ∧
      ∀ {n k : ℕ} {s : ℝ}, SepScore n k s → s ≤ a^n := by
  obtain ⟨a, ha, ha', hb⟩ := budget_of_improved hi
  exact ⟨a, ha, ha', fun hs => hs.bound_of_budget
    (by linarith : 0 < a) (by norm_num : (1:ℝ) ≤ 4) hb⟩

end E17.Refine
