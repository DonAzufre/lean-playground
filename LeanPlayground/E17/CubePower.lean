module

public import LeanPlayground.E17.Cube

/-!
# Tensor powers of the three-replica bound

The leading qutrit in each of the three registers forms a local triple. Grouping
these three qutrits together makes the moment matrix a Kronecker product.
The two bounds on its signs propagate by averaging positive tensor products.
-/

@[expose] public noncomputable section
namespace E17
open Matrix
open scoped ComplexOrder Kronecker

variable {H J : Type}

private def triTensor (A : COp H) (B : COp J) : COp (H × J) :=
  Matrix.of fun a b =>
    A (a.1.1, a.2.1.1, a.2.2.1) (b.1.1, b.2.1.1, b.2.2.1) *
    B (a.1.2, a.2.1.2, a.2.2.2) (b.1.2, b.2.1.2, b.2.2.2)

private lemma triTensor_one [DecidableEq H] [DecidableEq J] :
    triTensor (1 : COp H) (1 : COp J) = 1 := by
  ext a b
  simp [triTensor, Matrix.one_apply, Prod.ext_iff, ← ite_and, and_assoc, and_comm,
    and_left_comm]

private lemma triTensor_pt (A : COp H) (B : COp J) :
    triPT (triTensor A B) = triTensor (triPT A) (triPT B) := rfl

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

private lemma triTensor_upper [DecidableEq H] [DecidableEq J] {A : COp H} {B : COp J}
    {t : ℝ} (ha : ((2 : ℝ) • (1 : COp H) - A).PosSemidef) (hb : B.PosSemidef)
    (hb' : (t • (1 : COp J) - B).PosSemidef) :
    ((2 * t) • (1 : COp (H × J)) - triTensor A B).PosSemidef := by
  have he : (2 * t) • (1 : COp (H × J)) - triTensor A B =
      triTensor ((2 : ℝ) • 1 - A) B + triTensor ((2 : ℝ) • 1) (t • 1 - B) := by
    rw [← triTensor_one]
    ext a b
    simp only [triTensor, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Complex.real_smul, Complex.ofReal_mul]
    ring
  rw [he]
  exact (triTensor_psd ha hb).add (triTensor_psd
    (Matrix.PosSemidef.one.smul (show (0 : ℝ) ≤ 2 by norm_num)) hb')

private lemma cubeK_tensor (A : H → Matrix H H ℂ) (B : J → Matrix J J ℂ) :
    cubeK (fun x : H × J => A x.1 ⊗ₖ B x.2) = triTensor (cubeK A) (cubeK B) := by
  ext a b
  simp only [cubeK, triTensor, Matrix.of_apply, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

/-- The local two-sided comparison and the partial-transpose bound tensorise. -/
theorem cube_power (hl : (cubeH - cubeK eps).PosSemidef ∧ (cubeH + cubeK eps).PosSemidef)
    (hp : (triPT cubeH).PosSemidef ∧ ((2 : ℝ) • (1 : COp Qut) - triPT cubeH).PosSemidef)
    (n : ℕ) :
    ∃ P : COp (word 3 n), (P - cubeK (basis3 n)).PosSemidef ∧
      (P + cubeK (basis3 n)).PosSemidef ∧ (triPT P).PosSemidef ∧
      (((2 : ℝ)^n) • (1 : COp (word 3 n)) - triPT P).PosSemidef := by
  induction n with
  | zero =>
    have hk : cubeK (basis3 0) = 1 := by
      change cubeK (fun _ : Unit => (1 : Matrix Unit Unit ℂ)) = (1 : COp Unit)
      ext i j
      simp [cubeK, Matrix.one_apply, Subsingleton.elim i j]
    have ht : triPT (1 : COp (word 3 0)) = 1 := by
      change triPT (1 : COp Unit) = 1
      ext i j
      simp [triPT, Matrix.one_apply, Subsingleton.elim i j]
    refine ⟨1, ?_⟩
    rw [hk, ht, pow_zero, one_smul, sub_self]
    exact ⟨.zero, .add .one .one, .one, .zero⟩
  | succ n ih =>
    obtain ⟨P, hm, ha, hp₀, hp₁⟩ := ih
    have ht := triTensor_signs hl (show (P - cubeK (basis3 n)).PosSemidef ∧
      (P + cubeK (basis3 n)).PosSemidef from ⟨hm, ha⟩)
    have hk : cubeK (basis3 (n+1)) = triTensor (cubeK eps) (cubeK (basis3 n)) :=
      cubeK_tensor eps (basis3 n)
    refine ⟨triTensor cubeH P, ?_⟩
    rw [hk, pow_succ']
    have hpos := triTensor_psd hp.1 hp₀
    have hle := triTensor_upper hp.2 hp₀ hp₁
    rw [← triTensor_pt] at hpos hle
    exact ⟨ht.1, ht.2, hpos, hle⟩

end E17
