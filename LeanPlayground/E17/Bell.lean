module

public import LeanPlayground.E17.Registers
public import LeanPlayground.E17.Tensor
public import Mathlib.Tactic.FinCases

/-!
# Extracting Bell pairs in dimension two

A real skew unitary on Bob's qubit converts the singlet into the conventional
Bell state. The block conversion uses only local tensor products of unitaries.
-/

@[expose] public noncomputable section
namespace E17

open Matrix

private def turn : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = j then 0 else if i = 0 then 1 else -1

private theorem turn_unitary : turnᴴ * turn = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [turn, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

private theorem singlet_score : overlap (act 1 turn (rho 2)) = 2 := by
  norm_num [overlap, act, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kronecker, Matrix.one_apply, turn, rho, wedge, Complex.real_smul]

private theorem singlet_hermitian : (act 1 turn (rho 2)).IsHermitian := by
  have hr : (rho 2).IsHermitian := by
    ext ⟨i,j⟩ ⟨u,v⟩
    simp [rho, wedge, eq_comm, and_comm]
  unfold Matrix.IsHermitian act
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_mul, hr.eq, Matrix.mul_assoc]

theorem bell_witness (n : ℕ) :
    ∃ A B : Matrix (word 2 n) (word 2 n) ℂ,
      Aᴴ * A = 1 ∧ Bᴴ * B = 1 ∧ overlap (act A B (copies 2 n)) = (2:ℝ)^n := by
  induction n with
  | zero =>
    change ∃ A B : Matrix Unit Unit ℂ,
      Aᴴ * A = 1 ∧ Bᴴ * B = 1 ∧ overlap (act A B trivialPair) = (2:ℝ)^0
    refine ⟨1, 1, by simp, by simp, ?_⟩
    simp [overlap, act, Matrix.kronecker, trivialPair]
  | succ n ih =>
    obtain ⟨A,B,ha,hb,h⟩ := ih
    change ∃ U V : Matrix (Fin 2 × word 2 n) (Fin 2 × word 2 n) ℂ,
      Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ overlap (act U V (par (rho 2) (copies 2 n))) = _
    refine ⟨Matrix.kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ) A, Matrix.kronecker turn B,
      ?_, ?_, ?_⟩
    · simp only [Matrix.kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        Matrix.conjTranspose_one, Matrix.one_mul, ha, Matrix.one_kronecker_one]
    · simp only [Matrix.kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        turn_unitary, hb, Matrix.one_kronecker_one]
    · rw [act_par, overlap_par singlet_hermitian, singlet_score, h, pow_succ']

end E17
