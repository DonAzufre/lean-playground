module

public import LeanPlayground.E17.MergeBasic

/-! Bit strings and the expected number of retained coordinates. -/
@[expose] public noncomputable section
namespace E17.Merge

abbrev Bits (n : ℕ) := Fin n → Bool

variable {n : ℕ}

def flip (i : Fin n) (x : Bits n) : Bits n := Function.update x i (!(x i))

@[simp] theorem flip_flip (i : Fin n) (x : Bits n) : flip i (flip i x) = x := by
  simp [flip]

def gross (F : Bits n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ x : Bits n, if x i then (F x)^2 else 0

end E17.Merge
