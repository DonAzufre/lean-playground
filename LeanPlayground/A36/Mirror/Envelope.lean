module

public import LeanPlayground.A36.Mirror.Basic

/-! # A common upper bound for all the averaged character kernels -/

@[expose] public noncomputable section

namespace A36.Mirror

/-- A nonnegative majorant of the absolute kernel, with the same
majorant for every pair of multiplicative characters. -/
def Envelope (n : ℕ) [NeZero n] (B : ℝ) : Prop :=
  ∃ F : ZMod n → ZMod n → ZMod n → ZMod n → ℝ,
    (∀ x y z w (χ ψ : MulChar (ZMod n) ℂ), ‖kernel χ ψ x y z w‖ ≤ F x y z w) ∧
    ∑ x, ∑ y, ∑ z, ∑ w, F x y z w ≤ (n:ℝ)^3 * B

end A36.Mirror
