module

public import LeanPlayground.E17.MergeWalsh
public import LeanPlayground.E17.MergeEntropy
public import LeanPlayground.E17.MergeScalar

/-!
# A ceiling for joint binary steering signals

For an arbitrary real signal on the binary cube, the gross number of
retained coordinates minus the Shannon entropy of its squared Walsh
coefficients is at most n times the best one-bit value. No product
assumption on the signal or its spectrum is needed.

This is an upper bound for this objective only. It does not impose a
lower bound on the assistance cost of a general LOCC protocol.
-/

@[expose] public noncomputable section
namespace E17.Merge

open Real

variable {n : ℕ} {B : ℝ}
  (hB : ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
    1/2 + sqrt (r*(1-r)) - Estimate.mergeCost 3 r ≤ B)

private theorem gain_pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sqrt (a*b) = a * sqrt (a/(a+b) * (1-a/(a+b))) +
      b * sqrt (b/(b+a) * (1-b/(b+a))) := by
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · have hz := (add_eq_zero_iff_of_nonneg ha hb).mp h.symm
    simp [hz.1, hz.2]
  rw [add_comm b a, show 1-a/(a+b) = b/(a+b) by field_simp; ring,
    show 1-b/(a+b) = a/(a+b) by field_simp; ring,
    mul_comm (b/(a+b)), ← add_mul, div_mul_div_comm, Real.sqrt_div (mul_nonneg ha hb),
    Real.sqrt_mul_self h.le, mul_div_cancel₀ _ h.ne']

include hB in
private theorem gain {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * sqrt (a/(a+b) * (1-a/(a+b))) ≤
      a * (B-1/2) + a * Estimate.mergeCost 3 (a/(a+b)) := by
  have h := hB (a/(a+b)) (by positivity) (div_le_one_of_le₀ (le_add_of_nonneg_right hb)
    (add_nonneg ha hb))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [h]) ha

include hB in
private theorem coordinate (q : Bits n → ℝ) (hq : ∀ x, 0 ≤ q x)
    (hs : ∑ x, q x = 1) (i : Fin n) :
    ∑ x, sqrt (q x * q (flip i x)) ≤
      2 * ((B-1/2) + ∑ x, q x * Estimate.mergeCost 3 (q x / (q x + q (flip i x)))) := by
  let f (x : Bits n) := q x * (B-1/2) + q x * Estimate.mergeCost 3 (q x / (q x + q (flip i x)))
  calc
    _ ≤ ∑ x, (f x + f (flip i x)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [gain_pair (hq x) (hq (flip i x))]
      simp only [f, flip_flip]
      exact add_le_add (gain hB (hq x) (hq _)) (gain hB (hq _) (hq x))
    _ = _ := by
      rw [sum_flip_pair]
      simp only [f, Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul]

/-- A scalar upper bound on the one-bit objective extends to all real
normalised signals, allowing correlations across arbitrarily many bits. -/
theorem walsh_ceiling (F : Bits n → ℝ) (hF : energy F = 1) {B : ℝ}
    (hB : ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      1/2 + sqrt (r*(1-r)) - Estimate.mergeCost 3 r ≤ B) :
    gross F - entropy (spectrum F) ≤ (n:ℝ)*B := by
  obtain ⟨hs, hg⟩ := walsh_bound F hF
  have he := entropy_chain _ (spectrum_nonneg F) hs
  have hc := Finset.sum_le_sum (s := Finset.univ)
    fun i _ => coordinate hB _ (spectrum_nonneg F) hs i
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hc
  linarith only [hg, he, hc]

/-- Explicit numerical ceiling for the joint binary steering objective. -/
theorem walsh_upper (F : Bits n → ℝ) (hF : energy F = 1) :
    gross F - entropy (spectrum F) ≤ (n:ℝ) * 0.525504586 :=
  walsh_ceiling F hF (fun _ hr hr' => scalar_upper hr hr')

end E17.Merge
