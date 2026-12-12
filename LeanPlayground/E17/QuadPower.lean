module

public import LeanPlayground.E17.Quad

/-!
# Tensor powers of the four-replica bound

The leading qutrit in each of the four registers forms a local quadruple. Grouping
these four qutrits together makes the moment matrix a Kronecker product.
The two bounds on its signs propagate by averaging positive tensor products.
-/

@[expose] public noncomputable section
namespace E17
open Matrix
open scoped ComplexOrder Kronecker

variable {H J : Type}

private lemma fourTensor_one [DecidableEq H] [DecidableEq J] :
    fourTensor (1 : QOp H) (1 : QOp J) = 1 := by
  ext a b
  simp [fourTensor, Matrix.one_apply, Prod.ext_iff, ← ite_and, and_assoc, and_comm,
    and_left_comm]

private lemma fourTensor_pt (s : Mask) (A : QOp H) (B : QOp J) :
    fourTensor (quadPT s A) (quadPT s B) = quadPT s (fourTensor A B) := by
  obtain ⟨a, b, c, d⟩ := s
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private lemma fourTensor_scalars [DecidableEq H] [DecidableEq J] (c t : ℝ) :
    fourTensor (c • (1 : QOp H)) (t • (1 : QOp J)) =
      (c * t) • (1 : QOp (H × J)) := by
  rw [← fourTensor_one]
  ext a b
  simp only [fourTensor, Matrix.of_apply, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_mul]
  ring

variable [Fintype H] [Fintype J]

private lemma fourTensor_psd {A : QOp H} {B : QOp J}
    (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (fourTensor A B).PosSemidef :=
  (kron_psd ha hb).submatrix fun a : Four (H × J) =>
    ((a.1.1, a.2.1.1, a.2.2.1.1, a.2.2.2.1),
      (a.1.2, a.2.1.2, a.2.2.1.2, a.2.2.2.2))

private lemma fourTensor_signs {A C : QOp H} {B D : QOp J}
    (ha : (A - C).PosSemidef ∧ (A + C).PosSemidef)
    (hb : (B - D).PosSemidef ∧ (B + D).PosSemidef) :
    (fourTensor A B - fourTensor C D).PosSemidef ∧
    (fourTensor A B + fourTensor C D).PosSemidef := by
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  constructor
  · have he : fourTensor A B - fourTensor C D = (1/2 : ℝ) •
        (fourTensor (A + C) (B - D) + fourTensor (A - C) (B + D)) := by
      ext a b
      simp only [fourTensor, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat]
      ring
    rw [he]
    exact ((fourTensor_psd ha.2 hb.1).add (fourTensor_psd ha.1 hb.2)).smul hh
  · have he : fourTensor A B + fourTensor C D = (1/2 : ℝ) •
        (fourTensor (A + C) (B + D) + fourTensor (A - C) (B - D)) := by
      ext a b
      simp only [fourTensor, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat]
      ring
    rw [he]
    exact ((fourTensor_psd ha.2 hb.2).add (fourTensor_psd ha.1 hb.1)).smul hh

private lemma quadK_tensor (A : H → Matrix H H ℂ) (B : J → Matrix J J ℂ) :
    quadK (fun x : H × J => A x.1 ⊗ₖ B x.2) = fourTensor (quadK A) (quadK B) := by
  ext a b
  simp only [quadK, fourTensor, Matrix.of_apply, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

/-- The local pair of inequalities comparing the two signs lifts to every tensor power. -/
theorem fourPow_bound {A B : QOp Qut} (hm : (A - B).PosSemidef)
    (hp : (A + B).PosSemidef) (n : ℕ) :
    (fourPow A n - fourPow B n).PosSemidef ∧ (fourPow A n + fourPow B n).PosSemidef := by
  induction n with
  | zero =>
    change ((1 : QOp Unit) - 1).PosSemidef ∧ ((1 : QOp Unit) + 1).PosSemidef
    rw [sub_self]
    exact ⟨.zero, .add .one .one⟩
  | succ n ih => exact fourTensor_signs ⟨hm, hp⟩ ih

/-- A fixed choice of partial transpose acts on each site separately. -/
theorem fourPow_pt (s : Mask) (A : QOp Qut) (n : ℕ) :
    fourPow (quadPT s A) n = quadPT s (fourPow A n) := by
  induction n with
  | zero =>
    change (1 : QOp Unit) = quadPT s 1
    ext i j
    simp [quadPT, Matrix.one_apply, Subsingleton.elim i j]
  | succ n ih =>
    change fourTensor (quadPT s A) (fourPow (quadPT s A) n) =
      quadPT s (fourTensor A (fourPow A n))
    rw [ih, fourTensor_pt]

/-- A scalar multiple of the identity has the expected scalar tensor powers. -/
theorem fourPow_one (c : ℝ) (n : ℕ) :
    fourPow (c • (1 : QOp Qut)) n = (c^n) • (1 : QOp (word 3 n)) := by
  induction n with
  | zero =>
    rw [pow_zero, one_smul]
    rfl
  | succ n ih =>
    change fourTensor (c • (1 : QOp Qut)) (fourPow (c • (1 : QOp Qut)) n) =
      c^(n+1) • (1 : QOp (Qut × word 3 n))
    rw [ih, fourTensor_scalars, pow_succ']

/-- The moment matrix of the antisymmetric basis is the product of the local matrices. -/
theorem fourPow_K (n : ℕ) : fourPow (quadK eps) n = quadK (basis3 n) := by
  induction n with
  | zero =>
    change (1 : QOp Unit) = quadK (fun _ : Unit => (1 : Matrix Unit Unit ℂ))
    ext i j
    simp [quadK, Matrix.one_apply, Subsingleton.elim i j]
  | succ n ih =>
    change fourTensor (quadK eps) (fourPow (quadK eps) n) = _
    rw [ih]
    exact (quadK_tensor eps (basis3 n)).symm

end E17
