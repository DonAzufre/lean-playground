module

import LeanPlayground

/-! # Check the conclusions against Mathlib's cycle graph without local model definitions -/

open SimpleGraph

example {n : ℕ} (hn : 5 ≤ n) (hp : IsPrimePow n) (t : ℝ) (j : Fin n) :
    ∃ i : Fin n, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • (cycleGraph n).adjMatrix ℂ) i j‖ ^ 2
      ≠ 1 / (n : ℝ) :=
  A36.cycleGraph_noMixing hn (Or.inr (Or.inl hp)) t j

example (t : ℝ) (j : Fin 21) :
    ∃ i : Fin 21, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • (cycleGraph 21).adjMatrix ℂ) i j‖ ^ 2
      ≠ 1 / (21 : ℝ) := by
  simpa only [Nat.cast_ofNat] using A36.noMixing21.cycleGraph (by decide) t j

example (t : ℝ) (j : Fin 25) :
    ∃ i : Fin 25, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • (cycleGraph 25).adjMatrix ℂ) i j‖ ^ 2
      ≠ 1 / (25 : ℝ) := by
  simpa only [Nat.cast_ofNat] using A36.noMixing25.cycleGraph (by decide) t j

example (t : ℝ) (j : Fin 27) :
    ∃ i : Fin 27, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • (cycleGraph 27).adjMatrix ℂ) i j‖ ^ 2
      ≠ 1 / (27 : ℝ) := by
  have h : A36.NoMixing 27 := A36.noMixing_primePow (by decide +kernel) (by decide)
  simpa only [Nat.cast_ofNat] using h.cycleGraph (by decide) t j
