module

public import LeanPlayground.A36.ThreePrime.Collapse
public import LeanPlayground.A36.ThreePrime.Rescale
public import Mathlib.Analysis.Complex.Basic

/-! # Roots of unity at a valuation of residue characteristic zero -/

@[expose] public section

namespace A36.ThreePrime

open IsLocalRing Finset

/-- A root of unity is integral at every valuation. Its order cannot
drop upon reduction in characteristic zero, since reducing the vanishing
geometric sum at such a power would give a positive integer equal to zero. -/
theorem root_lift (V : ValuationSubring ℂ) [CharZero (ResidueField V)]
    {n : ℕ} [NeZero n] {x : ℂ} (hx : IsPrimitiveRoot x n) :
    ∃ u : V, (u : ℂ) = x ∧ IsPrimitiveRoot (residue V u) n := by
  let u : V := ⟨x, root_mem V (NeZero.pos n) hx.pow_eq_one⟩
  have hn : ¬ 0 ∣ n := fun h => NeZero.ne n (zero_dvd_iff.mp h)
  exact ⟨u, rfl, primitive_reduce V hn u hx⟩

end A36.ThreePrime
