module

public import LeanPlayground.A36.Cycle65.QRSign

/-!
# A finite minor test for the folded quadratic character matrix

Odd vectors identify a nonzero index with its negative. The resulting
column has eight nonzero coordinates before the output indices are
identified. On any two distinct pairs of rows and columns, a zero
determinant modulo thirteen forces a row or column with exactly one
nonzero entry. Here three of the four incidence tests suffice.
-/

@[expose] public section

namespace A36.Cycle65.Folded

open Finset

/-- Combine the columns at `j` and `-j` with opposite coefficients. -/
def L (i j : ZMod 13) : ℤ :=
  qrSign (i - j) - qrSign (i - -j)

theorem diag : ∀ i j : ZMod 13, j ≠ 0 → (L i j : ZMod 13) = 0 →
    L i j = 0 ∧ i ≠ j ∧ i ≠ -j := by decide +kernel

theorem countRow :
    ∀ j : ZMod 13, j ≠ 0 → #{i | L i j ≠ 0} = 8 := by decide +kernel

/-- Two representatives of distinct nonzero pairs. -/
def good (i j : ZMod 13) : Prop :=
  i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j ∧ i ≠ -j

instance (i j : ZMod 13) : Decidable (good i j) := by unfold good; infer_instance

set_option maxHeartbeats 5000000 in
theorem minors : ∀ i j s t : ZMod 13, good i j → good s t →
    (L i s = 0 ↔ L i t = 0) → (L j s = 0 ↔ L j t = 0) →
    (L s i = 0 ↔ L s j = 0) →
    ((L i s * L j t - L i t * L j s : ℤ) : ZMod 13) ≠ 0 := by
  decide +kernel

end A36.Cycle65.Folded
