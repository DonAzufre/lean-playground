module

public import LeanPlayground.E17.EntropyEstimate

/-! A typical subspace is indexed by masks. A true entry selects the
spectral subspace of dimension d−2 and total mass r. -/

@[expose] public noncomputable section
namespace E17.Merge

def maskProb (r : ℝ) {n : ℕ} (b : Fin n → Bool) : ℝ :=
  ∏ i, if b i then r else 1 - r

def maskCost (d : ℕ) {n : ℕ} (b : Fin n → Bool) : ℝ :=
  ∏ i, if b i then (d : ℝ) - 2 else 1

theorem maskProb_sum (r : ℝ) (n : ℕ) : ∑ b : Fin n → Bool, maskProb r b = 1 := by
  have h := Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun _ b => if b then r else 1 - r)
  simp at h
  exact h.symm

end E17.Merge
