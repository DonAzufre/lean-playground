module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Group.Defs

/-! # Number of nonzero coordinates of a finite vector -/

@[expose] public section
namespace A36

open scoped Classical

noncomputable def weight {ι K : Type*} [Fintype ι] [Zero K] (f : ι → K) : ℕ :=
  (Finset.univ.filter fun i => f i ≠ 0).card

end A36
