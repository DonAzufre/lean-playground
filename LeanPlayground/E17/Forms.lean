module

public import LeanPlayground.E17.Blocks
public import LeanPlayground.E17.Fidelity

@[expose] public noncomputable section
namespace E17
open Matrix

def hs2 {H J : Type} [Fintype H] [Fintype J] (A : Matrix J H ℂ) : ℝ :=
  (Aᴴ * A).trace.re

def fourth {H J : Type} [Fintype H] [Fintype J] (A : Matrix J H ℂ) : ℝ :=
  hs2 (A * Aᴴ)

def applyOp {H : Type} [Fintype H] (R : Bi H) (M : Matrix H H ℂ) : Matrix H H ℂ :=
  Matrix.of fun i j => (R *ᵥ (fun x => M x.1 x.2)) (i,j)

def form {H : Type} [Fintype H] (R : Bi H) (M : Matrix H H ℂ) : ℝ :=
  (Mᴴ * applyOp R M).trace.re

def cut {H J : Type} [Fintype H] [Fintype J] (A : Matrix J H ℂ) (Q : Matrix J J ℂ)
    (B : Matrix J H ℂ) : Matrix H H ℂ :=
  Aᴴ * Q * (B.map (star : ℂ → ℂ))

def supported {H : Type} [Fintype H] (R : Bi H) (M : Matrix H H ℂ) : Prop :=
  ∃ Z : Matrix H H ℂ, M = applyOp R Z

end E17
