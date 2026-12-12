module

public import LeanPlayground.E17.DimFourBasic

/-!
# Three-replica comparisons for the four-dimensional input

Tensoring both signs gives a comparison on every block. For product
tests, a chosen partial transpose is absorbed by conjugating the
matching factors of the test vector. The matrix labels range over six
edges while the individual skew matrices act on four sites.
-/

@[expose] public noncomputable section
namespace E17.DimFour
open Matrix
open scoped ComplexOrder Kronecker

variable {H J : Type}

private lemma triTensor_one [DecidableEq H] [DecidableEq J] :
    triTensor (1 : COp H) (1 : COp J) = 1 := by
  ext a b
  simp [triTensor, Matrix.one_apply, Prod.ext_iff, ← ite_and, and_assoc, and_comm,
    and_left_comm]

private lemma triTensor_pt (s : Mask3) (A : COp H) (B : COp J) :
    triTensor (partTr s A) (partTr s B) = partTr s (triTensor A B) := by
  obtain ⟨a, b, c⟩ := s
  cases a <;> cases b <;> cases c <;> rfl

private lemma triTensor_scalars [DecidableEq H] [DecidableEq J] (c t : ℝ) :
    triTensor (c • (1 : COp H)) (t • (1 : COp J)) =
      (c * t) • (1 : COp (H × J)) := by
  rw [← triTensor_one]
  ext a b
  simp only [triTensor, Matrix.of_apply, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_mul]
  ring

variable [Fintype H] [Fintype J]

private lemma triTensor_psd {A : COp H} {B : COp J}
    (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (triTensor A B).PosSemidef :=
  (kron_psd ha hb).submatrix fun a : Tri (H × J) =>
    ((a.1.1, a.2.1.1, a.2.2.1), (a.1.2, a.2.1.2, a.2.2.2))

private lemma triTensor_signs {A C : COp H} {B D : COp J}
    (ha : (A - C).PosSemidef ∧ (A + C).PosSemidef)
    (hb : (B - D).PosSemidef ∧ (B + D).PosSemidef) :
    (triTensor A B - triTensor C D).PosSemidef ∧
    (triTensor A B + triTensor C D).PosSemidef := by
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  constructor
  · have he : triTensor A B - triTensor C D = (1/2 : ℝ) •
        (triTensor (A + C) (B - D) + triTensor (A - C) (B + D)) := by
      ext a b
      simp only [triTensor, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat]
      ring
    rw [he]
    exact ((triTensor_psd ha.2 hb.1).add (triTensor_psd ha.1 hb.2)).smul hh
  · have he : triTensor A B + triTensor C D = (1/2 : ℝ) •
        (triTensor (A + C) (B + D) + triTensor (A - C) (B - D)) := by
      ext a b
      simp only [triTensor, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat]
      ring
    rw [he]
    exact ((triTensor_psd ha.2 hb.2).add (triTensor_psd ha.1 hb.1)).smul hh

private lemma kernel_tensor {P Q : Type} (A : P → Matrix H H ℂ) (B : Q → Matrix J J ℂ) :
    kernel (fun x : P × Q => A x.1 ⊗ₖ B x.2) = triTensor (kernel A) (kernel B) := by
  ext a b
  simp only [kernel, triTensor, Matrix.of_apply, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

/-- The local pair of inequalities comparing the two signs lifts to every tensor power. -/
private theorem triPow_bound {A B : COp Edge} (hm : (A - B).PosSemidef)
    (hp : (A + B).PosSemidef) (n : ℕ) :
    (triPow A n - triPow B n).PosSemidef ∧ (triPow A n + triPow B n).PosSemidef := by
  induction n with
  | zero =>
    change ((1 : COp Unit) - 1).PosSemidef ∧ ((1 : COp Unit) + 1).PosSemidef
    rw [sub_self]
    exact ⟨.zero, .add .one .one⟩
  | succ n ih => exact triTensor_signs ⟨hm, hp⟩ ih

/-- A fixed choice of partial transpose acts on each site separately. -/
private theorem triPow_pt (s : Mask3) (A : COp Edge) (n : ℕ) :
    triPow (partTr s A) n = partTr s (triPow A n) := by
  induction n with
  | zero =>
    change (1 : COp Unit) = partTr s 1
    ext i j
    simp [partTr, Matrix.one_apply, Subsingleton.elim i j]
  | succ n ih =>
    change triTensor (partTr s A) (triPow (partTr s A) n) =
      partTr s (triTensor A (triPow A n))
    rw [ih, triTensor_pt]

/-- A scalar multiple of the identity has the expected scalar tensor powers. -/
theorem triPow_one (n : ℕ) (c : ℝ) :
    triPow (c • (1 : COp Edge)) n = (c^n) • (1 : COp (word 6 n)) := by
  induction n with
  | zero =>
    rw [pow_zero, one_smul]
    rfl
  | succ n ih =>
    change triTensor (c • (1 : COp Edge)) (triPow (c • (1 : COp Edge)) n) =
      c^(n+1) • (1 : COp (Edge × word 6 n))
    rw [ih, triTensor_scalars, pow_succ']

/-- The moment matrix of the antisymmetric basis is the product of the local matrices. -/
theorem triPow_kernel (n : ℕ) : triPow (kernel edgeMat) n = kernel (basis n) := by
  induction n with
  | zero =>
    change (1 : COp Unit) = kernel (fun _ : Unit => (1 : Matrix Unit Unit ℂ))
    ext i j
    simp [kernel, Matrix.one_apply, Subsingleton.elim i j]
  | succ n ih =>
    change triTensor (kernel edgeMat) (triPow (kernel edgeMat) n) = _
    rw [ih]
    exact (kernel_tensor edgeMat (basis n)).symm

section
variable {T : Type}

private def masked (b : Bool) (z : ℂ) : ℂ := if b then star z else z

private def maskedVec (s : Mask3) (v : T → ℂ) (x : Tri T) : ℂ :=
  masked s.1 (v x.1) * masked s.2.1 (v x.2.1) *
    masked s.2.2 (v x.2.2)

private theorem masked_pair (b : Bool) (v : T → ℂ) (x y : T) :
    star (masked b (v x)) * masked b (v y) =
      star (v (if b then y else x)) * v (if b then x else y) := by
  cases b <;> simp [masked, mul_comm]

private def exchange (T : Type) (s : Mask3) : Tri T × Tri T ≃ Tri T × Tri T where
  toFun a := (pick s a.1 a.2, pick s a.2 a.1)
  invFun a := (pick s a.1 a.2, pick s a.2 a.1)
  left_inv := by
    intro a
    simp +contextual [pick]
  right_inv := by
    intro a
    simp +contextual [pick]

private theorem tri_term (P : COp T) (s : Mask3) (v : T → ℂ) (x y : Tri T) :
    star (maskedVec s v x) * (partTr s P x y * maskedVec s v y) =
      star (triVec v (pick s x y)) * (P (pick s x y) (pick s y x) * triVec v (pick s y x)) := by
  calc
    _ = P (pick s x y) (pick s y x) *
      (star (masked s.1 (v x.1)) * masked s.1 (v y.1)) *
      (star (masked s.2.1 (v x.2.1)) * masked s.2.1 (v y.2.1)) *
      (star (masked s.2.2 (v x.2.2)) * masked s.2.2 (v y.2.2)) := by
      simp only [partTr, Matrix.of_apply, maskedVec, star_mul]
      ring
    _ = _ := by
      simp only [masked_pair, triVec, pick, star_mul]
      ring

variable [Fintype T]

private theorem tri_expectation (P : COp T) (s : Mask3) (v : T → ℂ) :
    star (maskedVec s v) ⬝ᵥ (partTr s P *ᵥ maskedVec s v) =
      star (triVec v) ⬝ᵥ (P *ᵥ triVec v) := by
  let f (x : Tri T × Tri T) :=
    star (triVec v x.1) * (P x.1 x.2 * triVec v x.2)
  calc
    _ = ∑ x, f (exchange T s x) := by
      rw [Fintype.sum_prod_type]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => tri_term P s v x y
    _ = _ := by
      rw [(exchange T s).sum_comp, Fintype.sum_prod_type]
      simp only [f, dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]

end

/-- A two-sided comparison after a fixed partial transpose controls the
expectation of every tensor power on three identical replicas. -/
theorem Le.step {A B : COp Edge} (s : Mask3)
    (hm : (partTr s B - partTr s A).PosSemidef)
    (hp : (partTr s B + partTr s A).PosSemidef) : Le A B := by
  intro n v
  have h := (triPow_bound hm hp n).1
  rw [triPow_pt, triPow_pt] at h
  have hh := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg (maskedVec s v))).1
  rw [Matrix.sub_mulVec, dotProduct_sub, tri_expectation, tri_expectation, Complex.sub_re] at hh
  exact sub_nonneg.mp hh

end E17.DimFour
