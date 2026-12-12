module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Second moments of fiber sizes -/

@[expose] public noncomputable section

namespace A36.Flags

open Finset

/-- Sum the fraction of occupied positions on each length-`k` fiber once
for every occupied position in that fiber. -/
def second {n : ℕ} [NeZero n] (k : ℕ) [NeZero k] (T : Finset (ZMod n)) : ℝ :=
  ∑ x ∈ T, (#{i : ZMod k | x + ↑(n/k) * ↑i.val ∈ T} : ℝ) / k

end A36.Flags
