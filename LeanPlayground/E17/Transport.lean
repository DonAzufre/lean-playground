module

public import LeanPlayground.E17.Basic
public import Mathlib.Tactic.Linarith

/-!
# Partial transpose through local operations

The positive and negative certificates are kept separate. Testing them on
the sum and difference of two basis vectors suffices for the Bell bound.
-/

@[expose] public noncomputable section

namespace E17
open scoped ComplexOrder

theorem pt_smul {H : Type} (x : ℝ) (R : Bi H) :
    pt (x • R) = x • pt R := rfl

theorem overlap_smul {H : Type} [Fintype H] (x : ℝ) (R : Bi H) :
    overlap (x • R) = x * overlap R := by
  simp only [overlap, Matrix.smul_apply, ← Finset.smul_sum, Complex.smul_re, smul_eq_mul]

/-- Conjugating the second local Kraus operator transports a partial transpose. -/
theorem pt_act {H J : Type} [Fintype H] (A B : Matrix J H ℂ) (R : Bi H) :
    pt (act A B R) = act A (B.map (star : ℂ → ℂ)) (pt R) := by
  ext ⟨u, v⟩ ⟨s, t⟩
  simp only [pt, act, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, Matrix.kronecker, Matrix.kronecker_apply, Matrix.map_apply, star_mul, star_star,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  ring

private theorem entry_le {K : Type} [Fintype K] [DecidableEq K] {P N : Matrix K K ℂ}
    (hp : P.PosSemidef) (hn : N.PosSemidef) (u v : K) :
    (P u v - N u v).re ≤ ((P u u).re + (P v v).re + ((N u u).re + (N v v).re)) / 2 := by
  have sub := (Complex.nonneg_iff.mp <|
    hp.dotProduct_mulVec_nonneg (Pi.single u 1 - Pi.single v 1)).1
  have add := (Complex.nonneg_iff.mp <|
    hn.dotProduct_mulVec_nonneg (Pi.single u 1 + Pi.single v 1)).1
  have ps := congrArg Complex.re (hp.isHermitian.apply u v)
  have ns := congrArg Complex.re (hn.isHermitian.apply u v)
  simp only [star_sub, star_add, Pi.star_single, star_one, Matrix.mulVec_sub,
    Matrix.mulVec_add, Matrix.mulVec_single_one, add_dotProduct, sub_dotProduct,
    single_dotProduct, Pi.sub_apply, Pi.add_apply, Matrix.col_apply, one_mul,
    Complex.add_re, Complex.sub_re, Complex.star_def, Complex.conj_re] at sub add ps ns ⊢
  linarith

/-- The swap test on the transposed state is bounded by the sum of the two traces. -/
theorem overlap_le {H : Type} [Fintype H] [DecidableEq H] {R P N : Bi H}
    (hp : P.PosSemidef) (hn : N.PosSemidef) (h : pt R = P - N) :
    overlap R ≤ P.trace.re + N.trace.re := by
  have he (i j : H) : R (i,i) (j,j) = P (i,j) (j,i) - N (i,j) (j,i) := by
    change pt R (i,j) (j,i) = _
    rw [h, Matrix.sub_apply]
  have sw (X : Bi H) :
      ∑ i : H, ∑ j : H, (X (j,i) (j,i)).re = ∑ i : H, ∑ j : H, (X (i,j) (i,j)).re :=
    Finset.sum_comm
  simp only [overlap, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Complex.re_sum, he]
  apply le_trans (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => entry_le hp hn (i,j) (j,i))
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
  rw [sw P, sw N]
  exact le_of_eq (by ring)

end E17
