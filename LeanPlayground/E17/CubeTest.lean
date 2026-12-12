module

public import LeanPlayground.E17.Cube

/-! The partial transpose on the first replica is tested on a product
vector by conjugating exactly the first factor. -/

@[expose] public noncomputable section
namespace E17
open Matrix
open scoped ComplexOrder

variable {H : Type} [Fintype H]

private def testVec (v : H → ℂ) (x : Tri H) : ℂ :=
  star (v x.1) * v x.2.1 * v x.2.2

private def swapHeads (H : Type) : Tri H × Tri H ≃ Tri H × Tri H where
  toFun a := ((a.2.1,a.1.2),(a.1.1,a.2.2))
  invFun a := ((a.2.1,a.1.2),(a.1.1,a.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem test_identity (P : COp H) (v : H → ℂ) :
    star (testVec v) ⬝ᵥ (triPT P *ᵥ testVec v) =
      star (triVec v) ⬝ᵥ (P *ᵥ triVec v) := by
  let f (x : Tri H × Tri H) :=
    star (triVec v x.1) * (P x.1 x.2 * triVec v x.2)
  calc
    _ = ∑ x, f (swapHeads H x) := by
      rw [Fintype.sum_prod_type]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      change star (testVec v a) * (P (b.1,a.2) (a.1,b.2) * testVec v b) =
        star (triVec v (b.1,a.2)) * (P (b.1,a.2) (a.1,b.2) * triVec v (a.1,b.2))
      simp only [testVec, triVec, star_mul, star_star]
      ring
    _ = _ := by
      rw [(swapHeads H).sum_comp, Fintype.sum_prod_type]
      simp only [f, dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]

private theorem test_length (v : H → ℂ) :
    (star (testVec v) ⬝ᵥ testVec v).re = sqLen v ^ 3 := by
  have eq : star (testVec v) ⬝ᵥ testVec v = (star v ⬝ᵥ v) ^ 3 := by
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, pow_succ, pow_zero, one_mul]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    simp only [testVec, star_mul, star_star]
    ring
  have er : (sqLen v : ℂ) = star v ⬝ᵥ v := by
    refine Complex.ext rfl ?_
    exact (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg v)).2
  rw [eq, ← er, ← Complex.ofReal_pow, Complex.ofReal_re]

theorem cube_test {H : Type} [Fintype H] [DecidableEq H] (D : H → Matrix H H ℂ)
    (v : H → ℂ) (P : COp H) (c : ℝ) (h1 : (P - cubeK D).PosSemidef)
    (h2 : (c • (1 : COp H) - triPT P).PosSemidef) :
    (star (triVec v) ⬝ᵥ ((cubeK D) *ᵥ (triVec v))).re ≤ c * (sqLen v)^3 := by
  have ha := (Complex.nonneg_iff.mp (h1.dotProduct_mulVec_nonneg (triVec v))).1
  have hb := (Complex.nonneg_iff.mp (h2.dotProduct_mulVec_nonneg (testVec v))).1
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at ha
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, test_identity, Complex.sub_re, Complex.smul_re, smul_eq_mul, test_length] at hb
  exact (sub_nonneg.mp ha).trans (sub_nonneg.mp hb)

end E17
