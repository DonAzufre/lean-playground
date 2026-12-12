module

public import LeanPlayground.E17.RefineBasic
import Mathlib.Tactic.FinCases

/-! # Orthogonality of the skew basis and the length of encoded vectors -/

@[expose] public noncomputable section
namespace E17.Refine
open Matrix

private theorem local_gram (x y : Qut) :
    ((eps x)ᴴ * eps y).trace = if x = y then 2 else 0 := by
  fin_cases x <;> fin_cases y <;>
    norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, eps]

private theorem basis_gram {n : ℕ} (x y : word 3 n) :
    ((basis3 n x)ᴴ * basis3 n y).trace = if x = y then (2:ℂ)^n else 0 := by
  induction n with
  | zero =>
    change Unit at x y
    change (((1 : Matrix Unit Unit ℂ)ᴴ * 1).trace = if x = y then (2:ℂ)^0 else 0)
    simp
  | succ n ih =>
    change Qut × word 3 n at x y
    change ((Matrix.kronecker (eps x.1) (basis3 n x.2))ᴴ *
      Matrix.kronecker (eps y.1) (basis3 n y.2)).trace =
        if x = y then (2:ℂ)^(n+1) else 0
    rw [Matrix.kronecker, conjTranspose_kronecker,
      ← mul_kronecker_mul, trace_kronecker, local_gram, ih]
    by_cases h : x.2 = y.2 <;> simp [h, Prod.ext_iff, pow_succ', ite_mul]

theorem tr_code {n : ℕ} (u v : word 3 n → ℂ) :
    ((code (basis3 n) u)ᴴ * code (basis3 n) v).trace =
      (2:ℂ)^n * (star u ⬝ᵥ v) := by
  simp only [code, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul,
    Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    basis_gram, smul_eq_mul, mul_ite, mul_zero, Fintype.sum_ite_eq', dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem code_length {n : ℕ} (v : word 3 n → ℂ) :
    hs2 (code (basis3 n) v) = (2 : ℝ)^n * sqLen v := by
  rw [hs2, tr_code, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rfl

end E17.Refine
