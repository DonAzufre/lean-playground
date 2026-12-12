module

public import LeanPlayground.A36.Fourier
public import LeanPlayground.A36.Spectrum
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # The matrix exponential of cycle adjacency

Fourier modes diagonalize the two shifts. Exponentiating the intertwining relation
and multiplying by the inverse Fourier matrix gives every transition amplitude.
-/

@[expose] public section

namespace A36

/-- The sum of the two shifts. For `n ≥ 3` these give the two distinct neighbors. -/
noncomputable def adjacency (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.of fun i j => (if j = i + 1 then 1 else 0) + (if j = i - 1 then 1 else 0)

/-- Continuous-time quantum walk with the positive sign convention `exp(itA)`. -/
noncomputable def transition (n : ℕ) [NeZero n] (t : ℝ) : Matrix (ZMod n) (ZMod n) ℂ :=
  NormedSpace.exp (((t : ℂ) * Complex.I) • adjacency n)

private noncomputable def modes (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.of fun i k => character (i * k)

private noncomputable def dualModes (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.of fun k j => character (-(j * k)) / (n : ℂ)

variable {n : ℕ} [NeZero n]

private theorem modes_mul_dual (n : ℕ) [NeZero n] : modes n * dualModes n = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h (k : ZMod n) : i * k + -(j * k) = k * (i - j) := by ring
  simp only [modes, dualModes, Matrix.of_apply, ← mul_div_assoc, ← AddChar.map_add_eq_mul,
    h, ← Finset.sum_div, sum_character, sub_eq_zero]
  split
  · exact div_self (Nat.cast_ne_zero.mpr (NeZero.ne n))
  · exact zero_div _

private theorem adjacency_modes (n : ℕ) [NeZero n] :
    adjacency n * modes n = modes n * Matrix.diagonal (fun k => (eigenvalue k : ℂ)) := by
  refine Matrix.ext fun i k => ?_
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  simp only [adjacency, modes, Matrix.of_apply, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    sub_eq_add_neg, neg_mul, AddChar.map_add_eq_mul, eigenvalue_eq, mul_add]

private theorem transition_modes (n : ℕ) [NeZero n] (t : ℝ) :
    transition n t * modes n = modes n * Matrix.diagonal (phase t) := by
  let d : ZMod n → ℂ := fun k => ((t : ℂ) * Complex.I) * (eigenvalue k : ℂ)
  have h : SemiconjBy (modes n) (Matrix.diagonal d)
      (((t : ℂ) * Complex.I) • adjacency n) := by
    change modes n * Matrix.diagonal
      (((t : ℂ) * Complex.I) • (fun k : ZMod n => (eigenvalue k : ℂ))) = _
    rw [Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul, adjacency_modes]
  have he : NormedSpace.exp d = phase t := by
    funext k
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, phase]
    simp only [d, Complex.ofReal_mul, mul_right_comm (t : ℂ) Complex.I]
  have heq : modes n * NormedSpace.exp (Matrix.diagonal d) = transition n t * modes n := by
    open scoped Matrix.Norms.Operator in
      exact h.exp_right
  rw [Matrix.exp_diagonal, he] at heq
  exact heq.symm

/-- Every matrix entry is a Fourier amplitude indexed by the displacement. -/
theorem transition_apply (t : ℝ) (i j : ZMod n) :
    transition n t i j = amplitude (phase t) (i - j) := by
  have hf : transition n t = modes n * Matrix.diagonal (phase t) * dualModes n := by
    rw [← transition_modes, Matrix.mul_assoc, modes_mul_dual, Matrix.mul_one]
  rw [hf, Matrix.mul_apply, amplitude, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal]
  change character (i * k) * phase t k * (character (-(j * k)) / (n : ℂ)) = _
  rw [← mul_div_assoc, mul_comm _ (phase t k), mul_assoc, ← AddChar.map_add_eq_mul,
    sub_mul, sub_eq_add_neg]

/-- Uniformity from any fixed starting site is equivalent to the spectral criterion. -/
theorem transition_uniform_iff (t : ℝ) (j : ZMod n) :
    (∀ i, ‖transition n t i j‖ ^ 2 = 1 / (n : ℝ)) ↔ Uniform (phase (n := n) t) := by
  constructor
  · intro h i
    simpa only [transition_apply, add_sub_cancel_right] using h (i + j)
  · intro h i
    rw [transition_apply]
    exact h (i - j)

end A36
