module

public import LeanPlayground.E17.DimFourPower
public import LeanPlayground.E17.DimFourSupport
public import LeanPlayground.E17.DimFourTrace

/-!
# Dimension four from a local comparison to all tensor powers

The support basis has six labels, whereas each local register has four.
In the scale of the skew basis the squared norm per input is two. This
gives a factor of eight per input for the third reduced moment.
-/
@[expose] public noncomputable section
namespace E17.DimFour
open Matrix
open scoped ComplexOrder

theorem Le.trans {A B C : COp Edge} (h : Le A B) (g : Le B C) : Le A C :=
  fun n v => (h n v).trans (g n v)

theorem Le.checked (d : ℕ) (s : Mask3) {A B : IntOp}
    (hm : (cast (iBoth s B A false)).PosSemidef)
    (hp : (cast (iBoth s B A true)).PosSemidef) :
    Le (scaled d A) (scaled d B) := by
  apply Le.step s
  · have e : partTr s (scaled d B) - partTr s (scaled d A) =
        (d:ℝ)⁻¹ • cast (iBoth s B A false) := by
      ext x y
      simp [partTr, scaled, cast, iBoth, smul_sub]
    rw [e]
    exact hm.smul (by positivity : 0 ≤ (d:ℝ)⁻¹)
  · have e : partTr s (scaled d B) + partTr s (scaled d A) =
        (d:ℝ)⁻¹ • cast (iBoth s B A true) := by
      ext x y
      simp [partTr, scaled, cast, iBoth, smul_add]
    rw [e]
    exact hp.smul (by positivity : 0 ≤ (d:ℝ)⁻¹)

theorem scaled_start {d : ℕ} (hd : 0 < d) (A : IntOp) :
    scaled d (iScale d A) = cast A := by
  ext x y
  simp [scaled, cast, iScale, Complex.real_smul, hd.ne']

theorem scaled_end (d t : ℕ) :
    scaled d (iScale t iUnit) = ((t:ℝ)/d) • (1 : COp Edge) := by
  ext x y
  simp [scaled, cast, iScale, iUnit, Matrix.one_apply, Complex.real_smul,
    apply_ite (Int.cast : ℤ → ℂ), div_eq_mul_inv, mul_comm]

private theorem length {H : Type} [Fintype H] (v : H → ℂ) :
    (star (triVec v) ⬝ᵥ triVec v).re = sqLen v ^ 3 := by
  have h : star (triVec v) ⬝ᵥ triVec v = (star v ⬝ᵥ v) ^ 3 := by
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, pow_succ, pow_zero, one_mul]
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    simp only [triVec, star_mul]
    ring
  have er : (sqLen v : ℂ) = star v ⬝ᵥ v := by
    refine Complex.ext rfl ?_
    exact (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg v)).2
  rw [h, ← er, ← Complex.ofReal_pow, Complex.ofReal_re]

theorem purity_of_comparison {β : ℝ} (hb : 0 < β)
    (hc : Le (kernel edgeMat) (β • (1 : COp Edge)))
    (n : ℕ) (M : Matrix (word 4 n) (word 4 n) ℂ) (hm : supported (copies 4 n) M) :
    (8/β)^n * sixth M ≤ (hs2 M)^3 := by
  obtain ⟨v, hv, he⟩ := support n M hm
  have h := hc n v
  rw [triPow_kernel, triPow_one, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    Complex.smul_re, smul_eq_mul, length] at h
  rw [he, hv, kernel_trace]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (8/β)^n)).trans_eq ?_
  rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hb.ne', mul_pow _ (sqLen v),
    ← pow_mul, mul_comm n 3, pow_mul]
  norm_num

end E17.DimFour
