module

public import LeanPlayground.E17.RefineBasic

/-! # Tensor powers with the replicas grouped into registers -/
@[expose] public noncomputable section
namespace E17.Refine
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def unzip (ι : Type) (n : ℕ) : (ι → word 3 (n+1)) ≃ (ι → Qut) × (ι → word 3 n) where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun x := fun i => (x.1 i, x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem ampl_one (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    ampl (1 : Op (ι → Qut)) n = 1 := by
  induction n with
  | zero =>
    ext x y
    have : x = y := funext fun i => (Subsingleton.elim (α := Unit) (x i) (y i))
    simp [ampl, Matrix.one_apply, this]
  | succ n ih =>
    ext x y
    simp only [ampl, Matrix.of_apply, ih, Matrix.one_apply]
    simp only [← (unzip ι n).injective.eq_iff (a := x) (b := y), Prod.ext_iff]
    simp [unzip, ← ite_and]
    apply ite_congr (propext and_comm) (fun _ => rfl) (fun _ => rfl)

theorem ampl_mul (A B : Op (ι → Qut)) (n : ℕ) :
    ampl (A*B) n = ampl A n * ampl B n := by
  induction n with
  | zero =>
    ext x y
    simp [ampl, Matrix.mul_apply, show Fintype.card (ι → word 3 0) = 1 from
      Fintype.card_eq_one_iff.mpr ⟨fun _ => (), fun z => funext fun i =>
        Subsingleton.elim (α := Unit) (z i) ()⟩]
  | succ n ih =>
    ext x y
    rw [Matrix.mul_apply, ← Equiv.sum_comp (unzip ι n).symm, Fintype.sum_prod_type]
    simp only [ampl, Matrix.of_apply, ih, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_mul_mul_comm]
    rfl

omit [Fintype ι] [DecidableEq ι] in
theorem ampl_star (A : Op (ι → Qut)) (n : ℕ) : ampl Aᴴ n = (ampl A n)ᴴ := by
  induction n with
  | zero => ext; simp [ampl]
  | succ n ih =>
    ext x y
    simp only [ampl, Matrix.of_apply, ih, Matrix.conjTranspose_apply, star_mul']

theorem ampl_pow (A : Op (ι → Qut)) (n k : ℕ) : ampl (A ^ k) n = (ampl A n) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, ampl_one]
  | succ k ih => rw [pow_succ, pow_succ, ampl_mul, ih]

end E17.Refine
