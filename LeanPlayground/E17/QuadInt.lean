module

public import LeanPlayground.E17.Quad

/-! Integer entries for the finite four-replica certificates. -/
@[expose] public noncomputable section

namespace E17

abbrev IMat := Four Qut → Four Qut → ℤ

def castQ (Z : IMat) : QOp Qut := Matrix.of fun x y => (Z x y : ℂ)

def iPT (s : Mask) (Z : IMat) : IMat :=
  fun x y => Z (pick4 s x y) (pick4 s y x)

def iUnit : IMat := fun x y => if x = y then 1 else 0

def iBoth (s : Mask) (A B : IMat) (sign : Bool) : IMat :=
  iPT s (fun x y => if sign then A x y + B x y else A x y - B x y)

end E17
