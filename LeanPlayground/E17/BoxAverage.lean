module

public import LeanPlayground.E17.BoxBasic

/-! # Averaging a continuation over a binomial number of retained pairs -/

@[expose] public noncomputable section
namespace E17.Box

/-- Expected value of `v (j+X)` where `X` counts successes on n remaining sites. -/
def average (p : ℝ) (v : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => v j
  | n+1, j => p * average p v n (j+1) + (1-p) * average p v n j

end E17.Box
