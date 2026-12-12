module

public import LeanPlayground.E17.Results
public import LeanPlayground.E17.Fidelity

/-! Compress each local auxiliary register to a coordinate-dependent amplitude. -/

@[expose] public noncomputable section

namespace E17.Weak

def compress {H J : Type} [DecidableEq H] (f : J → H → ℝ) : Matrix H (J × H) ℂ :=
  Matrix.of fun x y => if x = y.2 then (f y.1 x : ℂ) else 0

theorem act_compress {H J : Type} [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]
    (f g : J → H → ℝ) (R : Bi H) (x y : H × H) :
    act (compress f) (compress g) (par (bellProj J) R) x y =
      ((((Fintype.card J : ℝ)⁻¹ * (∑ t, f t x.1 * g t x.2) *
        (∑ t, f t y.1 * g t y.2) : ℝ) : ℂ)) * R x y := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  simp [act, Matrix.mul_apply, Matrix.kronecker, Fintype.sum_prod_type, compress, par,
    bellProj, Matrix.vecMulVec, bellVector, Complex.real_smul, apply_ite (star : ℂ → ℂ),
    ite_mul, mul_ite]
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  ring

end E17.Weak
