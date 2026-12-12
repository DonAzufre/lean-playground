module

public import LeanPlayground.E17.PureBound

/-!
# Orthogonality forced by a two-term pure input

For orthonormal right factors the two left factors contribute their
squared lengths to the Hilbert–Schmidt norm. Testing on each right
factor forces these lengths to agree. Testing on superpositions then
forces the left factors to be orthogonal, also in the zero case.
-/

@[expose] public noncomputable section
namespace E17
open Matrix
open scoped ComplexOrder

namespace PurePair

variable {H J : Type} [Fintype H] [Fintype J]

private theorem length_re (v : H → ℂ) : ∑ i, ‖v i‖^2 = (star v ⬝ᵥ v).re := by
  simp [dotProduct, Complex.re_sum, Complex.conj_mul', ← Complex.ofReal_pow]

private theorem length_im (v : H → ℂ) : (star v ⬝ᵥ v).im = 0 :=
  (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg v)).2.symm

omit [Fintype J] in
private theorem rank_one (u : J → ℂ) (v w : H → ℂ) :
    vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  funext j
  simp only [Matrix.mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem gram {u₁ u₂ : J → ℂ}
    (h : ∀ c d : ℂ, 2 * (star (c • u₁ + d • u₂) ⬝ᵥ (c • u₁ + d • u₂)).re ≤
      ((star u₁ ⬝ᵥ u₁).re + (star u₂ ⬝ᵥ u₂).re) * (star c*c + star d*d).re) :
    star u₁ ⬝ᵥ u₁ = star u₂ ⬝ᵥ u₂ ∧ star u₁ ⬝ᵥ u₂ = 0 := by
  have h₁ := h 1 0
  have h₂ := h 0 1
  simp at h₁ h₂
  have he : star u₁ ⬝ᵥ u₁ = star u₂ ⬝ᵥ u₂ := by
    exact Complex.ext (by linarith) (by rw [length_im, length_im])
  refine ⟨he, ?_⟩
  let z := star u₁ ⬝ᵥ u₂
  have hh := h 1 (star z)
  have hz : star u₂ ⬝ᵥ u₁ = star z := star_dotProduct _ _
  simp only [one_smul, star_add, star_smul, star_star, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hz, star_one, one_mul, he] at hh
  change 2 * ((star u₂ ⬝ᵥ u₂ + z * star z) +
    star z * (z + z * (star u₂ ⬝ᵥ u₂))).re ≤ _ at hh
  rw [mul_add (star z), ← mul_assoc (star z)] at hh
  simp only [Complex.star_def, Complex.conj_mul', Complex.mul_conj', ← Complex.ofReal_pow,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
    zero_mul, sub_zero] at hh
  change z = 0
  exact norm_eq_zero.mp (by nlinarith only [hh, sq_nonneg ‖z‖])

end PurePair
open PurePair

/-- For a wedge with orthonormal right factors, exact Bell extraction
requires the left Gram matrix to be a scalar multiple of the identity. -/
theorem pure_pair {H J : Type} [Fintype H] [Fintype J] {u₁ u₂ : J → ℂ}
    {v₁ v₂ : H → ℂ} {M : Matrix J H ℂ}
    (hm : M = vecMulVec u₁ v₂ - vecMulVec u₂ v₁)
    (h : ∀ w : H → ℂ, 2 * (∑ i, ‖(M *ᵥ w) i‖^2) ≤ hs2 M * (∑ i, ‖w i‖^2))
    (h₁ : star v₁ ⬝ᵥ v₁ = 1) (h₂ : star v₂ ⬝ᵥ v₂ = 1) (h₀ : star v₁ ⬝ᵥ v₂ = 0) :
    star u₁ ⬝ᵥ u₁ = star u₂ ⬝ᵥ u₂ ∧ star u₁ ⬝ᵥ u₂ = 0 := by
  have h₃ : star v₂ ⬝ᵥ v₁ = 0 := by rw [star_dotProduct, h₀, star_zero]
  have ht : hs2 M = (star u₁ ⬝ᵥ u₁).re + (star u₂ ⬝ᵥ u₂).re := by
    rw [hs2, hm]
    simp only [conjTranspose_sub, conjTranspose_vecMulVec, Matrix.sub_mul, Matrix.mul_sub,
      vecMulVec_mul_vecMulVec, Matrix.trace_sub, trace_vecMulVec, dotProduct_smul, smul_eq_mul,
      h₁, h₂, h₀, h₃, mul_zero, mul_one, sub_zero, zero_sub, sub_neg_eq_add, Complex.add_re]
  apply gram
  intro c d
  let w := c • star v₂ - d • star v₁
  have hw : M *ᵥ w = c • u₁ + d • u₂ := by
    rw [hm, Matrix.sub_mulVec, rank_one, rank_one, dotProduct_comm v₂, dotProduct_comm v₁]
    simp only [w, sub_dotProduct, smul_dotProduct, h₁, h₂, h₀, h₃, smul_eq_mul, mul_one,
      mul_zero, sub_zero, zero_sub, neg_smul, sub_neg_eq_add]
  have hn : star w ⬝ᵥ w = star c * c + star d * d := by
    rw [dotProduct_comm]
    simp only [w, star_sub, star_smul, star_star, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, h₁, h₂, h₀, h₃, smul_eq_mul, mul_one, mul_zero]
    ring
  simpa only [hw, ht, length_re, hn] using h w

end E17
