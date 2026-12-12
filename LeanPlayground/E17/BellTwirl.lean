module

public import LeanPlayground.E17.BoxTwirl
public import LeanPlayground.E17.Operational

/-!
# A finite twirl that decouples the Bell subspace

Signed shifts preserve the Bell vector under the joint action of a
unitary and its conjugate. The mean joint operator is the Bell projector.
The average conjugation therefore removes all coherences between the
Bell vector and its orthogonal complement.
-/

@[expose] public noncomputable section
namespace E17
open Matrix

def bellTwirl {k : ℕ} (R : Bi (Out k)) : Bi (Out k) :=
  (Fintype.card (Box.Local (2 ^ k)) : ℝ)⁻¹ •
    ∑ i : Box.Local (2 ^ k), act (Box.signedShift i)
      ((Box.signedShift i).map (star : ℂ → ℂ)) R

theorem bellTwirl_sum {k : ℕ} {I : Type} [Fintype I] (S : I → Bi (Out k)) :
    bellTwirl (∑ i, S i) = ∑ i, bellTwirl (S i) := by
  simp only [bellTwirl, act, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  exact Finset.sum_comm

private theorem bell_fixed {H : Type} [Fintype H] [DecidableEq H] (U : Matrix H H ℂ)
    (hu : Uᴴ * U = 1) :
    (kronecker U (U.map (star : ℂ → ℂ)))ᴴ * bellProj H = bellProj H := by
  have hv : (kronecker U (U.map (star : ℂ → ℂ)))ᴴ *ᵥ bellVector H = bellVector H := by
    funext ⟨a,b⟩
    have h := congrArg (fun M => M a b) hu
    simpa [Matrix.mulVec, dotProduct, bellVector, Fintype.sum_prod_type, Matrix.kronecker,
      Matrix.mul_apply, Matrix.one_apply, star_mul', mul_ite] using h
  rw [bellProj, Matrix.mul_smul, Matrix.mul_vecMulVec, hv]

private theorem bell_mean (d : ℕ) [NeZero d] :
    (Fintype.card (Box.Local d) : ℝ)⁻¹ •
      ∑ i : Box.Local d, kronecker (Box.signedShift i)
        ((Box.signedShift i).map (star : ℂ → ℂ)) = bellProj (Fin d) := by
  have hn : (Fintype.card (Box.Local d) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  ext ⟨a,b⟩ ⟨x,y⟩
  have hs : (∑ i : Box.Local d, Box.signedShift i a x * star (Box.signedShift i b y)) =
      if b = a ∧ y = x then (Fintype.card (Box.Local d) : ℂ) /
        (Fintype.card (Fin d) : ℂ) else 0 := by
    simpa only [mul_comm] using Box.shift_moment d b a y x
  simp only [bellProj, Matrix.smul_apply, Matrix.sum_apply, Matrix.kronecker,
    Matrix.kronecker_apply, Matrix.map_apply, hs, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast, vecMulVec_apply, bellVector, Pi.star_apply]
  have hc (z : ℂ) : (Fintype.card (Box.Local d) : ℂ)⁻¹ *
      ((Fintype.card (Box.Local d) : ℂ) / z) = z⁻¹ := by
    rw [div_eq_mul_inv, inv_mul_cancel_left₀ hn]
  by_cases ha : a = b <;> by_cases hx : x = y <;>
    simp only [ha, hx, eq_self, and_self, ↓reduceIte, hc] <;> simp [ha, hx, Ne.symm]

theorem bellTwirl_mul {k : ℕ} (R : Bi (Out k)) :
    bellTwirl R * bellProj (Out k) = bellProj (Out k) * R * bellProj (Out k) := by
  have h (i : Box.Local (2 ^ k)) :
      act (Box.signedShift i) ((Box.signedShift i).map (star : ℂ → ℂ)) R * bellProj (Out k) =
      kronecker (Box.signedShift i) ((Box.signedShift i).map (star : ℂ → ℂ)) * R *
        bellProj (Out k) := by
    rw [act, Matrix.mul_assoc (_ * R), bell_fixed _ (Box.shift_unit i)]
  rw [bellTwirl, Matrix.smul_mul, Matrix.sum_mul]
  simp only [h, ← Matrix.sum_mul, ← Matrix.smul_mul, bell_mean]

end E17
