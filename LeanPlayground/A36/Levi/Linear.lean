module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Complex.Basic

/-!
# Local uniqueness for a time-dependent linear equation

The matrix norm below is the largest absolute value of its entries.
Multiplying by the number of columns bounds the Lipschitz constant in
the sup norm. Continuity of the matrix at time zero gives a common
bound on an interval about zero.
-/

@[expose] public section

namespace A36.Levi

open Finset Filter Topology
open scoped NNReal

variable {d : ℕ}

private theorem matrix_lipschitz (A : Fin d → Fin d → ℂ) (B : ℝ≥0) (h : ‖A‖ ≤ B) :
    LipschitzWith ((d : ℝ≥0)*B) (fun y : Fin d → ℂ => fun i => ∑ j, A i j * y j) := by
  refine lipschitzWith_iff_norm_sub_le.mpr fun x y =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Pi.sub_apply, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h₁ (j : Fin d) : ‖A i j * x j - A i j * y j‖ ≤ B * ‖x - y‖ := by
    rw [← mul_sub, norm_mul]
    exact mul_le_mul ((norm_le_pi_norm (A i) j).trans ((norm_le_pi_norm A i).trans h))
      (norm_le_pi_norm (x-y) j) (norm_nonneg _) B.2
  refine (sum_le_sum fun j _ => h₁ j).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    NNReal.coe_mul, NNReal.coe_natCast, mul_assoc]

/-- A homogeneous linear system with continuous coefficients near zero
preserves its zero initial condition. -/
theorem linear_zero (A : ℝ → Fin d → Fin d → ℂ) (f : ℝ → Fin d → ℂ)
    (hA : ContinuousAt A 0) (h₀ : f 0 = 0)
    (hf : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (fun i => ∑ j, A t i j * f t j) t) :
    ∀ᶠ t in 𝓝 (0:ℝ), f t = 0 := by
  let B : ℝ≥0 := ‖A 0‖₊ + 1
  have hB : ∀ᶠ t in 𝓝 (0:ℝ), ‖A t‖ ≤ B := by
    apply hA.norm.tendsto.eventually_le_const
    simp [B]
  let v (t : ℝ) (y : Fin d → ℂ) (i : Fin d) := ∑ j, A t i j * y j
  refine ODE_solution_unique_of_eventually (K := d*B) (v := v)
    (s := fun _ => Set.univ) (f := f) (g := fun _ => 0) ?_ ?_ ?_ h₀
  · exact hB.mono fun t ht => (matrix_lipschitz (A t) B ht).lipschitzOnWith
  · exact hf.mono fun t ht => ⟨ht, Set.mem_univ _⟩
  · refine Eventually.of_forall fun t => ⟨?_, Set.mem_univ _⟩
    have hv : v t 0 = 0 := by ext; simp [v]
    rw [hv]
    exact hasDerivAt_const t (0 : Fin d → ℂ)

end A36.Levi
