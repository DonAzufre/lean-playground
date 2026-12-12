module

public import LeanPlayground.E17.Signs
public import LeanPlayground.E17.Sectors

/-!
# Outcome space for a weak measurement block

An outcome records the sign choices and the three sectors of each input.
Only the sign choices guide the local measurements.
-/

@[expose] public noncomputable section

namespace E17.Weak

abbrev Outcome (n : ℕ) := (Fin n → Bool) × (Fin n → Fin 3)

variable {n : ℕ}

def weight (z : Outcome n) : ℝ :=
  (Fintype.card (Fin n → Bool) : ℝ)⁻¹ * (1/3 : ℝ)^n *
    amp z.1 (fun i => sign (z.2 i)) ^ 2

def count (g : Fin n → Bool) (e : Fin n → Fin 3) : ℕ :=
  ∑ i, if wins (g i) (e i) then 1 else 0

def yieldCount (z : Outcome n) : ℕ := count z.1 z.2

end E17.Weak
