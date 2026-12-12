module

public import Mathlib.Basic.Real.Basic

/-! # Local constants for the averaged reflection estimate -/

@[expose] public noncomputable section

namespace A36.Mirror

/-- One bound per prime, independent of the exponent. -/
def factor (p : ℕ) : ℝ :=
  if p ≤ 7 then 1 else if p = 11 then 70/100 else if p = 13 then 628/1000 else 56/100

end A36.Mirror
