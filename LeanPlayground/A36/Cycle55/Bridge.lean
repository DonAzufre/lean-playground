module

public import LeanPlayground.A36.Cycle55.Enumeration
public import LeanPlayground.A36.FiveRows.Support

/-! # Applying the five-row inequalities to eleven columns -/

@[expose] public section

namespace A36.Cycle55

open Finset FiveRows
open scoped Classical

/-- The width bounds for the reduced array are incompatible with any
nonempty support pattern on the five by eleven grid. -/
theorem impossible {K : Type} [Field K] [CharP K 11]
    (w : K) (hw : IsPrimitiveRoot w 5) (B : ZMod 5 → ZMod 11 → K)
    (hpos : ∃ r j, B r j ≠ 0) (hsym : ∀ r j, B (-r) (-j) = B r j)
    (hr : ∀ r, weight (B r) ≤ 5) (hc : ∀ j, weight (fun r => B r j) ≤ 2)
    (hsum : ∑ l : ZMod 5, width (fun j => ∑ r : ZMod 5, B r j * w ^ (l.val * r.val)) ≤ 22) :
    False := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨u, a, b, c, hu, -, hodd, ht, hbc, hmax, hA⟩ :=
    FiveRows.sort (by decide) w hw B hsym hsum
  obtain ⟨hp, H⟩ := bounds (by decide) u hu B hpos hsym hr hc a b c hbc hA
  refine support_impossible _ a b c hodd ht hbc hp hmax H.hS H.hsym H.hrow H.hcol
    H.h1 H.h2 ?_ ?_ H.hzero H.hnos H.hsum0 H.ha1 H.hc1 H.hc0
  · intro ha _ I hi hj
    have := H.h3 I hi hj
    omega
  · intro ha _ hc I hi
    have := H.h3s (by omega) I hi
    omega

end A36.Cycle55
