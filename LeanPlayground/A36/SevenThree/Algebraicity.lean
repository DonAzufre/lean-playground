module

public import LeanPlayground.A36.SevenThree.Core
public import LeanPlayground.A36.Ternary.Algebraicity

/-! # Algebraicity for cycles of length seven times three or nine -/

@[expose] public section

namespace A36.SevenThree

theorem algebraic {d : ℕ} [NeZero (d * 3)] (hle : d ≤ 3)
    (hd : ∃ k : ℕ, d = 3 ^ k) (t : ℝ)
    (hu : Uniform (phase (n := 7 * (d * 3)) t)) (i : ZMod (7 * (d * 3))) :
    IsAlgebraic ℚ (phase t i) := by
  refine Ternary.algebraic (q := 7) (by decide) (by decide) ?_ hd t hu i
  intro K _ _ w hw
  exact impossible hle hw

end A36.SevenThree
