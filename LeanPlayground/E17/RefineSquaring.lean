module

public import LeanPlayground.E17.RefineTensor

/-! # Squaring an amplified test by repeated Cauchy–Schwarz -/
@[expose] public noncomputable section
namespace E17.Refine

open Matrix
open scoped ComplexOrder

variable {H : Type} [Fintype H]

theorem repVec_unit (ι : Type) [Fintype ι] [DecidableEq ι] (v : H → ℂ) (hv : sqLen v = 1) :
    sqLen (repVec (ι := ι) v) = 1 := by
  have he : star v ⬝ᵥ v = 1 := by
    have er : (sqLen v : ℂ) = star v ⬝ᵥ v := by
      refine Complex.ext rfl ?_
      exact (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg v)).2
    rw [← er, hv, Complex.ofReal_one]
  have hp := Fintype.prod_sum (κ := fun _ : ι => H) (fun _ i => star (v i) * v i)
  simp only [dotProduct, Pi.star_apply] at he
  simp only [sqLen, repVec, dotProduct, Pi.star_apply, star_prod, ← Finset.prod_mul_distrib,
    ← hp, he, Finset.prod_const_one, Complex.one_re]

theorem expectation_square (v : H → ℂ) (hv : sqLen v = 1) (D : Op H) :
    (star v ⬝ᵥ (D *ᵥ v)).re ^ 2 ≤ (star v ⬝ᵥ ((Dᴴ * D) *ᵥ v)).re := by
  let col (w : H → ℂ) : Matrix H Unit ℂ := Matrix.of fun i _ => w i
  have hc := hs2_cs (col v) (col (D *ᵥ v))
  have he (a b : H → ℂ) : ((col a)ᴴ * col b).trace = star a ⬝ᵥ b := by
    simp [col, Matrix.trace, Matrix.mul_apply, dotProduct]
  rw [hs2, hs2, he, he, he, ← sqLen, hv, one_mul, Matrix.star_mulVec,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec] at hc
  exact hc

theorem expectation_iterate [DecidableEq H] (v : H → ℂ) (hv : sqLen v = 1)
    {D : Op H} (hd : D.IsHermitian) (k : ℕ) :
    (star v ⬝ᵥ (D *ᵥ v)).re ^ (2^k : ℕ) ≤ (star v ⬝ᵥ ((D ^ (2^k : ℕ)) *ᵥ v)).re := by
  induction k generalizing D with
  | zero => simp
  | succ k ih =>
    have hc := expectation_square v hv D
    rw [hd.eq] at hc
    rw [pow_succ', pow_mul, pow_mul, sq D]
    exact (pow_le_pow_left₀ (sq_nonneg _) hc _).trans (ih (by simpa [sq] using hd.pow 2))

theorem square_test {ι : Type} [Fintype ι] [DecidableEq ι] (A : Op (ι → Qut)) {n : ℕ}
    (v : word 3 n → ℂ) (hv : sqLen v = 1) (k : ℕ) :
    (test A v) ^ (2 * 2^k : ℕ) ≤ test ((Aᴴ * A) ^ (2^k : ℕ)) v := by
  have h := repVec_unit ι v hv
  rw [pow_mul, test, test, ampl_pow, ampl_mul, ampl_star]
  exact (pow_le_pow_left₀ (sq_nonneg _) (expectation_square _ h _) _).trans
    (expectation_iterate _ h (Matrix.isHermitian_conjTranspose_mul_self _) k)

end E17.Refine
