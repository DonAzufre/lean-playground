module

public import LeanPlayground.A36.FiveThree.Core
public import LeanPlayground.A36.Ternary.Algebraicity

/-! # Algebraicity for cycles of length five times a positive power of three -/

@[expose] public section

namespace A36.FiveThree

theorem algebraic {d : ℕ} [NeZero (d * 3)] (hd : ∃ k : ℕ, d = 3 ^ k) (t : ℝ)
    (hu : Uniform (phase (n := 5 * (d * 3)) t)) (i : ZMod (5 * (d * 3))) :
    IsAlgebraic ℚ (phase t i) := by
  refine Ternary.algebraic (q := 5) (by decide) (by decide) ?_ hd t hu i
  intro K _ _ w hw
  exact impossible hw

end A36.FiveThree
