module

public import LeanPlayground.E17.PureSupport
public import LeanPlayground.E17.Leaf

/-!
# Replaying an exact protocol after common filters

Both parties may apply the same linear map on each copy. The maps on
different copies can be different, and even singular. This is a statement
about the support and zero loss of a continuation. A filter need not be a
trace-preserving preparation.
-/

@[expose] public noncomputable section
namespace E17
open Matrix
open scoped Kronecker ComplexOrder

variable {d n : ℕ}

def commonFilter (d : ℕ) : (n : ℕ) → (Fin n → Matrix (Fin d) (Fin d) ℂ) →
    Matrix (word d n) (word d n) ℂ
  | 0, _ => (1 : Matrix Unit Unit ℂ)
  | n+1, F => F 0 ⊗ₖ commonFilter d n (fun i => F i.succ)

private theorem one_commute (A : Matrix (Fin d) (Fin d) ℂ) :
    (A ⊗ₖ A) * rho d = rho d * (A ⊗ₖ A) := by
  rw [rho, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  ext ⟨x,y⟩ ⟨s,t⟩
  have w (x y : Fin d × Fin d) : wedge d x y =
      (if x = y then 1 else 0) - (if x = y.swap then 1 else 0) := by
    simp [wedge, Prod.ext_iff]
  simp only [Matrix.mul_apply, w, Matrix.kronecker_apply, mul_sub, sub_mul,
    ite_mul, mul_ite, mul_one, one_mul, zero_mul, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  rw [Fintype.sum_eq_single (y,x)]
  · change A x s * A y t - A x t * A y s =
      A x s * A y t - (if (x,y) = (x,y) then A y s * A x t else 0)
    simp [mul_comm]
  · intro z hz
    have h : (x,y) ≠ z.swap := fun he => hz (congrArg Prod.swap he).symm
    simp [h]

theorem common_commute (F : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    let T := commonFilter d n F
    (T ⊗ₖ T) * copies d n = copies d n * (T ⊗ₖ T) := by
  induction n with
  | zero =>
    change _ * (1 : Bi (word d 0)) = 1 * _
    rw [Matrix.mul_one, Matrix.one_mul]
  | succ n ih =>
    let T := commonFilter d n (fun i => F i.succ)
    let e := shuffle (Fin d) (word d n)
    have ht : (F 0 ⊗ₖ T) ⊗ₖ (F 0 ⊗ₖ T) =
        ((F 0 ⊗ₖ F 0) ⊗ₖ (T ⊗ₖ T)).submatrix e e := by
      ext x y
      exact mul_mul_mul_comm _ _ _ _
    change ((F 0 ⊗ₖ T) ⊗ₖ (F 0 ⊗ₖ T)) * par (rho d) (copies d n) =
      par (rho d) (copies d n) * ((F 0 ⊗ₖ T) ⊗ₖ (F 0 ⊗ₖ T))
    have hi : (T ⊗ₖ T) * copies d n = copies d n * (T ⊗ₖ T) := ih _
    rw [ht, par_eq, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_commute, hi]

theorem common_support (hd : 2 ≤ d) (F : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    SupportLE (act (commonFilter d n F) (commonFilter d n F) (copies d n)) (copies d n) := by
  intro L K i he
  have hz := zero_row (copies_state hd n).1 K i he
  have eq := common_commute F
  dsimp only at eq
  unfold act Matrix.kronecker
  rw [eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  simp [Matrix.mul_apply,hz]

theorem Run.common {J : Type} [Fintype J] [DecidableEq J]
    {A B : Matrix J (word d n) ℂ} {S : Bi (Fin 2)}
    (h : Run (Fin 2) (act A B (copies d n)) S) (hd : 2 ≤ d)
    (he : S.trace.re * 2 = overlap S) (F : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    ∃ T, Run (Fin 2) (act (A * commonFilter d n F) (B * commonFilter d n F) (copies d n)) T ∧
      T.trace.re * 2 = overlap T := by
  rw [← act_act]
  exact h.exact_of_support ((copies_state hd n).1.mul_mul_conjTranspose_same _) he
    (SupportLE.act (common_support hd F) A B)

end E17
