module

public import LeanPlayground.A36.PrimeGrid
public import LeanPlayground.A36.Cycle55.Bridge

/-! # The five-by-eleven support obstruction implies algebraicity on C₅₅ -/

@[expose] public section

namespace A36.Cycle55

open Finset FiveRows

/-- The 55-cycle satisfies the coprime grid hypotheses. Every row mode
has width at most its slice size before reduction. Their sum is at most
22 because the original array contains at most two entries per column. -/
theorem algebraic (t : ℝ) (hu : Uniform (phase (n := 55) t)) (i : ZMod 55) :
    IsAlgebraic ℚ (phase t i) := by
  by_contra hi
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨K, _, _, w, B, hw, hpos, hs, hr, hc, A, _, ha, hd⟩ :=
    PrimeGrid.necessary (q := 5) (p := 11) (by decide) (by decide) t hu i hi
  exact impossible w hw B hpos hs hr hc
    (le_trans (sum_le_sum (fun l _ => (width_le_iff _ (A l)).mpr (hd l))) ha)

end A36.Cycle55
