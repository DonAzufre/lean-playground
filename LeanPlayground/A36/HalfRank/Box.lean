module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

/-! # Values of polynomials with bounded nonnegative coefficients -/

@[expose] public noncomputable section

namespace A36.HalfRank

/-- The value set uses an open upper endpoint both for the exponents and for
the coefficients. This allows splitting a large box into translated copies. -/
def box {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℂ) (H : ℕ) : Set ℂ :=
  {z | ∃ a : (ι → Fin H) → ℕ, (∀ e, a e < 2^H) ∧
    z = ∑ e, (a e:ℂ) * ∏ i, x i ^ (e i).val}

end A36.HalfRank
