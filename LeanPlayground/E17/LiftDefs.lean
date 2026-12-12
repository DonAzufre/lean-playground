module

public import LeanPlayground.E17.SteerDefs

/-!
# Coherent deletion in arbitrary dimension

Alice and Bob retain an input of local dimension d whenever the proposed
deletion removes neither endpoint of the hidden edge. The weight of the
corresponding sector is proportional to d−1. On a miss it is one.
-/

@[expose] public noncomputable section
namespace E17.Weak.Lift

abbrev Pick (d : ℕ) := Fin (d+1) × Bool × Bool
abbrev Picks (d n : ℕ) := Fin n → Pick d
abbrev Samples (d n : ℕ) := Picks d n × Hit n

def mult (d : ℕ) (b : Bool) : ℝ := if b then 1 else (d:ℝ)-1

def factors (d : ℕ) {n : ℕ} (b : Hit n) : ℝ := ∏ i, mult d (b i) / ((d:ℝ)+1)

def val (d : ℕ) (b : Bool) (t : Bool × Bool) : ℝ :=
  (2 * (1 - (d:ℝ) * (if b then 1 else 0)) + (2-d) * sgn t.1) / Real.sqrt d - sgn t.2

def bias {d n : ℕ} (g : Picks d n) (b : Hit n) : ℝ :=
  a0 + a (Fin n × Fin (d+1)) * ∑ i, val d (b i) (g i).2

def prob {d n : ℕ} (z : Samples d n) : ℝ :=
  ((4*(d:ℝ))^n)⁻¹ * factors d z.2 * bias z.1 z.2 ^ 2

def out {d n : ℕ} (z : Samples d n) := hits z.2

/-- A block protocol must work for every stored state and continuation.
Its output has a variable number of normalized antisymmetric pairs. -/
def Produces {Ω : Type} [Fintype Ω] (d n a : ℕ) (p : Ω → ℝ) (y : Ω → ℕ) : Prop :=
  ∀ {H : Type} [Fintype H] [DecidableEq H] (T : Bi H) (k : ℕ) (f : ℕ → ℝ),
    (∀ m, Score k (par (copies d m) T) (f m)) →
    Score k (par (copies 2 a) (par (copies (d+1) n) T)) (∑ w, p w * f (y w))

end E17.Weak.Lift
