module

public import LeanPlayground.E17.Sparse
public import LeanPlayground.E17.Protocol

/-!
# Two qutrit pairs and one Bell target

Alice's initial filter keeps the six off-diagonal words. Bob omits one
symbol in both coordinates, attenuating repeated words by 1/√2.
Alice can then distinguish three pairs of words without measuring the
orientation within each pair.
-/
@[expose] public noncomputable section
namespace E17.Two
open Matrix

abbrev H := (word 3 2).basis

def A : Matrix H H ℂ :=
  diagonal (fun z => if z.1 = z.2.1 then 0 else 1)

def b (j : Fin 3) (z : H) : ℂ :=
  if z.1 = j ∨ z.2.1 = j then 0 else if z.1 = z.2.1 then (Real.sqrt (1/2) : ℂ) else 1

def B (j : Fin 3) : Matrix H H ℂ := diagonal (b j)

def letter (j : Fin 3) (t : Fin 2) : Fin 3 := if t = 0 then j+1 else j+2

def x (j i : Fin 3) (t : Fin 2) : H :=
  if i = 0 then (letter j t, letter j (1-t), ())
  else if i = 1 then (letter j t, j, ())
  else (j, letter j t, ())

def y (j i : Fin 3) (l t : Fin 2) : H :=
  if i = 0 then (letter j (1-t), letter j (if l = 0 then t else 1-t), ())
  else if i = 1 then (letter j (1-t), letter j l, ())
  else (letter j l, letter j (1-t), ())

def a (i : Fin 3) (t : Fin 2) : ℂ := if i = 0 ∨ t = 0 then 1 else -1

end E17.Two
