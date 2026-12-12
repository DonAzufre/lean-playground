module

public import LeanPlayground.E17.Signs

/-! The classical records and branch weights of the qutrit protocol. -/

@[expose] public noncomputable section
namespace E17.Weak

abbrev Choice := Fin 3 × Bool
abbrev Guess (n : ℕ) := Fin n → Choice
abbrev Hit (n : ℕ) := Fin n → Bool
abbrev Draw (n : ℕ) := Guess n × Hit n

variable {n : ℕ}

/-- False records that Alice's symbol lies in Bob's retained pair. -/
def hits (b : Hit n) : ℕ := ∑ i, if b i then 0 else 1

def tilt (g : Guess n) (b : Hit n) : ℝ :=
  a0 + a (Fin n × Fin 3) * ∑ i, (Real.sqrt 2 * sgn (b i) - sgn (g i).2)

def prob3 (z : Draw n) : ℝ :=
  ((4:ℝ)^n)⁻¹ * (1/3:ℝ)^n * tilt z.1 z.2 ^ 2

def yield3 (z : Draw n) := hits z.2

end E17.Weak
