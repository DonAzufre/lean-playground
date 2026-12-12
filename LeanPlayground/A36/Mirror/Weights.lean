module

public import LeanPlayground.A36.Mirror.Basic

/-! # Matrix entries for the prime-order reflection sum -/

@[expose] public noncomputable section

namespace A36.Mirror

open scoped Classical

/-- Bound for the normalized two-character sum. -/
def amp (p : ℕ) : ℝ :=
  if p = 11 then 2/3 else if p = 13 then 605/1000 else 54/100

/-- The two flags say whether each character is principal. The two numbers
count the nonzero entries on each side. -/
def table (p : ℕ) (l : ℝ) (a b : Bool) (i j : ℕ) : ℝ :=
  if a then
    if b then
      if i = 2 then (if j = 2 then l*(l+2) else if j = 1 then l else l^2)
      else if i = 1 then l
      else (if j = 2 then l^2 else if j = 1 then l else 1)
    else if j = 2 then (if i = 2 then 2*p*l else if i = 1 then p*l else 0)
    else 0
  else if i = 2 then
    if b then (if j = 2 then 2*p*l else if j = 1 then p*l else 0)
    else if j = 2 then p*l^2*amp p else 0
  else 0

/-- Indicator of a nonzero coordinate. -/
def nz {p : ℕ} (x : ZMod p) : ℕ := if x = 0 then 0 else 1

/-- Average over scalar multiples of the prescribed four entries. -/
def entry {p : ℕ} (χ ψ : MulChar (ZMod p) ℂ) (x y z w : ZMod p) : ℝ :=
  let i := nz x + nz y
  let j := nz z + nz w
  table p (p-1) (decide (χ = 1)) (decide (ψ = 1)) i j / (p-1:ℝ)^(i+j)

end A36.Mirror
