module

public import LeanPlayground.E17.Cube

/-! # Three replicas of the six-dimensional skew space in dimension four -/

@[expose] public noncomputable section
namespace E17.DimFour
open Matrix

abbrev Edge := Fin 6
abbrev Site := Fin 4

def lo : Edge → Site := ![0,0,0,1,1,2]
def hi : Edge → Site := ![1,2,3,2,3,3]

def edgeMat (a : Edge) : Matrix Site Site ℂ := Matrix.of fun i j =>
  if i = lo a ∧ j = hi a then 1 else if i = hi a ∧ j = lo a then -1 else 0

def basis : (n : ℕ) → word 6 n → Matrix (word 4 n) (word 4 n) ℂ
  | 0 => fun _ => (1 : Matrix Unit Unit ℂ)
  | n+1 => fun x => Matrix.kronecker (edgeMat x.1) (basis n x.2)

def encode {H J : Type} [Fintype J] (D : J → Matrix H H ℂ) (v : J → ℂ) := ∑ x, v x • D x

def kernel {H J : Type} [Fintype H] (D : J → Matrix H H ℂ) : COp J :=
  Matrix.of fun a b =>
    ((D a.1)ᴴ * D b.2.2 * (D a.2.1)ᴴ * D b.2.1 * (D a.2.2)ᴴ * D b.1).trace

abbrev Mask3 := Tri Bool

def pick {H : Type} (s : Mask3) (x y : Tri H) : Tri H :=
  (if s.1 then y.1 else x.1, if s.2.1 then y.2.1 else x.2.1,
    if s.2.2 then y.2.2 else x.2.2)

def partTr {H : Type} (s : Mask3) (A : COp H) : COp H :=
  Matrix.of fun x y => A (pick s x y) (pick s y x)

def triTensor {H J : Type} (A : COp H) (B : COp J) : COp (H × J) :=
  Matrix.of fun a b => A (a.1.1, a.2.1.1, a.2.2.1) (b.1.1, b.2.1.1, b.2.2.1) *
    B (a.1.2, a.2.1.2, a.2.2.2) (b.1.2, b.2.1.2, b.2.2.2)

def triPow (A : COp Edge) : (n : ℕ) → COp (word 6 n)
  | 0 => (1 : COp Unit)
  | n+1 => triTensor A (triPow A n)

def Le (A B : COp Edge) : Prop :=
  ∀ (n : ℕ) (v : word 6 n → ℂ),
    (star (triVec v) ⬝ᵥ (triPow A n *ᵥ triVec v)).re ≤
    (star (triVec v) ⬝ᵥ (triPow B n *ᵥ triVec v)).re

abbrev IntOp := Tri Edge → Tri Edge → ℤ

def cast (A : IntOp) : COp Edge := Matrix.of fun x y => (A x y : ℂ)
def iBoth (s : Mask3) (A B : IntOp) (sign : Bool) : IntOp :=
  fun x y => if sign then A (pick s x y) (pick s y x) + B (pick s x y) (pick s y x)
    else A (pick s x y) (pick s y x) - B (pick s x y) (pick s y x)
def iScale (d : ℕ) (A : IntOp) : IntOp := fun x y => (d:ℤ) * A x y
def iUnit : IntOp := fun x y => if x = y then 1 else 0
def scaled (d : ℕ) (A : IntOp) : COp Edge := (d:ℝ)⁻¹ • cast A

end E17.DimFour
