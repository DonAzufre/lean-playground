module

public import LeanPlayground.A36.Levi.Quadratic

/-!
# Quadratic coefficients for the equal-height penalty
-/

@[expose] public noncomputable section

namespace A36.Levi

/-- Penalize variations inside each level set of the height vector. -/
def coeff {ι : Type} (w : ι → ℝ) (lam δ L : ℝ) (i j : ι) : ℝ :=
  3 * |w i - w j| + δ - 3 / 4 * lam - (if w i = w j then L else 0)

end A36.Levi
