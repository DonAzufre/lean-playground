module

public import LeanPlayground.E17.SixthCut

/-! Four-replica operators, grouped by party. -/
@[expose] public noncomputable section
namespace E17
open Matrix

abbrev Four (H : Type) := H × H × H × H
abbrev QOp (H : Type) := Matrix (Four H) (Four H) ℂ
abbrev Mask := Bool × Bool × Bool × Bool

def eighth {H J : Type} [Fintype H] [Fintype J] (A : Matrix J H ℂ) : ℝ :=
  hs2 ((A * Aᴴ)*(A * Aᴴ))

def quadK {H : Type} [Fintype H] (D : H → Matrix H H ℂ) : QOp H :=
  Matrix.of fun a b =>
    ((D a.1)ᴴ * D b.1 * (D a.2.1)ᴴ * D b.2.2.2 * (D a.2.2.1)ᴴ * D b.2.2.1 *
      (D a.2.2.2)ᴴ * D b.2.1).trace

def pick4 {H : Type} (s : Mask) (x y : Four H) : Four H :=
  (if s.1 then y.1 else x.1, if s.2.1 then y.2.1 else x.2.1,
   if s.2.2.1 then y.2.2.1 else x.2.2.1, if s.2.2.2 then y.2.2.2 else x.2.2.2)

def quadPT {H : Type} (s : Mask) (M : QOp H) : QOp H :=
  Matrix.of fun a b => M (pick4 s a b) (pick4 s b a)

def quadVec {H : Type} (v : H → ℂ) (x : Four H) := v x.1 * v x.2.1 * v x.2.2.1 * v x.2.2.2

def fourTensor {H J : Type} (A : QOp H) (B : QOp J) : QOp (H × J) :=
  Matrix.of fun a b =>
    A (a.1.1, a.2.1.1, a.2.2.1.1, a.2.2.2.1) (b.1.1, b.2.1.1, b.2.2.1.1, b.2.2.2.1) *
    B (a.1.2, a.2.1.2, a.2.2.1.2, a.2.2.2.2) (b.1.2, b.2.1.2, b.2.2.1.2, b.2.2.2.2)

def fourPow (A : QOp Qut) : (n : ℕ) → QOp (word 3 n)
  | 0 => (1 : QOp Unit)
  | n+1 => fourTensor A (fourPow A n)

end E17
