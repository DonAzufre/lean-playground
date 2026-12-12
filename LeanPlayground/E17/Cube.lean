module

public import LeanPlayground.E17.Forms

/-! Three replicas of a local register for the third reduced moment. -/

@[expose] public noncomputable section
namespace E17
open Matrix

abbrev Tri (H : Type) := H × H × H
abbrev COp (H : Type) := Matrix (Tri H) (Tri H) ℂ
abbrev Qut := Fin 3

def sixth {H J : Type} [Fintype H] [Fintype J] (A : Matrix J H ℂ) : ℝ :=
  ((A * Aᴴ) * (A * Aᴴ) * (A * Aᴴ)).trace.re

def eps (a : Qut) : Matrix Qut Qut ℂ := Matrix.of fun i j =>
  if (a,i,j) = ((0,1,2) : Tri Qut) ∨ (a,i,j) = ((1,2,0) : Tri Qut) ∨
     (a,i,j) = ((2,0,1) : Tri Qut) then 1
  else if a = i ∨ i = j ∨ j = a then 0 else -1

def basis3 : (n : ℕ) → word 3 n → Matrix (word 3 n) (word 3 n) ℂ
  | 0 => fun _ => (1 : Matrix Unit Unit ℂ)
  | n+1 => fun x => Matrix.kronecker (eps x.1) (basis3 n x.2)

def code {H : Type} [Fintype H] (D : H → Matrix H H ℂ) (v : H → ℂ) :=
  ∑ x : H, v x • D x

def cubeK {H : Type} [Fintype H] (D : H → Matrix H H ℂ) : COp H :=
  Matrix.of fun a b =>
    ((D a.1)ᴴ * D b.2.2 * (D a.2.1)ᴴ * D b.1 * (D a.2.2)ᴴ * D b.2.1).trace

def cubeH : COp Qut :=
  Matrix.of fun a b =>
    (if a = b then 2 else 0) - (1/2 : ℂ) *
      (if a.1 = b.1 then wedge 3 a.2 b.2 else 0) +
      (1/2 : ℂ) * eps a.1 a.2.1 a.2.2 * eps b.1 b.2.1 b.2.2

def triPT {H : Type} (R : COp H) : COp H :=
  Matrix.of fun a b => R (b.1, a.2) (a.1, b.2)

def triVec {H : Type} (v : H → ℂ) (x : Tri H) := v x.1 * v x.2.1 * v x.2.2

def sqLen {H : Type} [Fintype H] (v : H → ℂ) : ℝ := (star v ⬝ᵥ v).re

end E17
