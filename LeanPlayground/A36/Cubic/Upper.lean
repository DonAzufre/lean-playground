module

public import LeanPlayground.A36.Cubic.Coarea
import LeanPlayground.A36.Cubic.Median
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cubic upper bound from leverage on outer cuts

Compute the exact energy of a single cut using the vanishing row sums.
The leverage estimate then gives a quadratic in the relative size of
the cut. Its maximum occurs at 5/28. Summing the layers and applying
Cauchy–Schwarz to the errors gives the cubic bound.
-/

@[expose] public noncomputable section

namespace A36.Cubic

open Finset

variable {ι : Type*} [Fintype ι]

private theorem mark_energy (K : ι → ι → ℝ) (hK : ∀ i j, K i j = K j i)
    (A : Finset ι) :
    energy K (mark A) = 2 * ((∑ i ∈ A, ∑ j, K i j) - ∑ i ∈ A, ∑ j ∈ A, K i j) := by
  classical
  have pair (i j : ι) : |mark A i - mark A j| * K i j =
      mark A i * K i j + mark A j * K j i - 2 * (mark A i * (mark A j * K i j)) := by
    rw [hK j i]
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp [mark, hi, hj]
    ring
  have one : (∑ i, ∑ j, mark A i * K i j) = ∑ i ∈ A, ∑ j, K i j := by
    simp_rw [← mul_sum]
    exact sum_mark _ _
  have two : (∑ i, ∑ j, mark A j * K j i) = ∑ i ∈ A, ∑ j, K i j := by
    rw [sum_comm]
    exact one
  have both : (∑ i, ∑ j, mark A i * (mark A j * K i j)) = ∑ i ∈ A, ∑ j ∈ A, K i j := by
    simp_rw [← mul_sum, sum_mark]
  unfold energy
  simp only [pair, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  simp only [← mul_sum] at one both
  rw [one, two, both]
  ring

private def kernel (P : ι → ι → ℝ) (i j : ι) := P i i + P j j - 2 * P i j

private theorem kernel_energy {n : ℕ} (hn : Fintype.card ι = n) {r : ℝ}
    (P : ι → ι → ℝ) (hsym : ∀ i j, P i j = P j i)
    (hzero : ∀ i, ∑ j, P i j = 0) (htr : ∑ i, P i i = r) (A : Finset ι) :
    energy (kernel P) (mark A) =
      2 * (((n:ℝ) - 2 * A.card) * (∑ i ∈ A, P i i) + A.card * r +
        2 * (∑ i ∈ A, ∑ j ∈ A, P i j)) := by
  have sym (i j : ι) : kernel P i j = kernel P j i := by
    unfold kernel
    rw [hsym i j, add_comm]
  have total (B : Finset ι) :
      (∑ i ∈ A, ∑ j ∈ B, kernel P i j) =
        B.card * (∑ i ∈ A, P i i) + A.card * (∑ i ∈ B, P i i) -
          2 * ∑ i ∈ A, ∑ j ∈ B, P i j := by
    simp only [kernel, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  rw [mark_energy _ sym, total univ, total A, card_univ, hn, htr]
  simp only [hzero, sum_const_zero]
  ring

private theorem quadratic {s a e D W : ℝ} (hs : 0 ≤ s) (hs' : 2*s ≤ 1)
    (ha : 0 ≤ a) (he : 0 ≤ e) (hD : 0 ≤ D)
    (hW : W ≤ (1/4 + 7/4*s + e)*a + D) :
    (1-2*s)*W+a ≤ (305/224+e)*a+D := by
  have hq : 1+(1-2*s)*(1/4+7/4*s+e) ≤ 305/224+e := by
    linarith only [sq_nonneg (s-5/28), mul_nonneg hs he]
  linarith only [mul_le_mul_of_nonneg_left hW (sub_nonneg.mpr hs'),
    mul_le_mul_of_nonneg_right hq ha, mul_nonneg hs hD]

private theorem single_cut {n r a e D L Q : ℝ}
    (hn : 0 < n) (hr : 0 < r) (ha : 0 ≤ a) (ha' : 2*a ≤ n) (he : 0 ≤ e) (hD : 0 ≤ D)
    (hL : n/r*L ≤ (1/4 + 7/4*(a/n) + e)*a + D) (hQ : Q ≤ a) :
    2*((n-2*a)*L+a*r+2*Q) ≤ 2*r*(a*(305/224+e+2/r)+D) := by
  have hs : 2*(a/n) ≤ 1 := by rw [← mul_div_assoc, div_le_iff₀ hn, one_mul]; exact ha'
  have h := quadratic (div_nonneg ha hn.le) hs ha he hD hL
  have h₁ : r*((1-2*(a/n))*(n/r*L)+a) = (n-2*a)*L+a*r := by
    field_simp
  have h₂ : r*(a*(305/224+e+2/r)+D) = r*((305/224+e)*a+D)+2*a := by
    field_simp
    ring
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left h hr.le, hQ]

private theorem linear_error {n B m : ℝ} {x d : ι → ℝ} (hn : 0 < n)
    (h₂ : ∑ i, (x i - m)^2 ≤ 2*n) (hd₂ : ∑ i, d i^2 ≤ 4*B) :
    (∑ i, d i * |x i-m|) / n ≤ Real.sqrt (8*B/n) := by
  apply Real.le_sqrt_of_sq_le
  have h := sum_mul_sq_le_sq_mul_sq univ d (fun i => |x i-m|)
  simp only [sq_abs] at h
  have hb : 0 ≤ 4*B := (sum_nonneg (fun i _ => sq_nonneg (d i))).trans hd₂
  have h' := h.trans (mul_le_mul hd₂ h₂ (sum_nonneg fun _ _ => sq_nonneg _) hb)
  rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hn) hn]
  linarith only [mul_le_mul_of_nonneg_right h' hn.le]

/-- The upper bound for the cubic distance moment from a trace estimate
and leverage bounds on the two families of strict level sets. -/
theorem upper {n : ℕ} (hn : Fintype.card ι = n) (hn₀ : 0 < n)
    (x : ι → ℝ) {m h r B ε : ℝ}
    (hx : ∑ i, x i = 0) (hx₂ : ∑ i, x i^2 = (n:ℝ))
    (hh : ∑ i, |x i-m| = (n:ℝ)*h)
    (hm₁ : 2*#{i | m < x i} ≤ n) (hm₂ : 2*#{i | x i < m} ≤ n)
    (hr : 0 < r) (P : ι → ι → ℝ) (hsym : ∀ i j, P i j = P j i)
    (hzero : ∀ i, ∑ j, P i j = 0) (htr : ∑ i, P i i = r)
    (hcap : ∀ A : Finset ι, (∑ i ∈ A, ∑ j ∈ A, P i j) ≤ A.card)
    (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (hd₂ : ∑ i, d i^2 ≤ 4*B)
    (hpref : ∀ A : Finset ι, Outer x m A → 2*A.card ≤ n →
      (n:ℝ)/r*(∑ i ∈ A, P i i) ≤
        (1/4+7/4*(A.card/n:ℝ)+7/(4*Real.sqrt n))*A.card + ∑ i ∈ A, d i)
    (h₃ : (∑ i, ∑ j, |x i-x j|^3)/(n:ℝ)^2 ≤
      2/(r*n)*(∑ i, ∑ j, |x i-x j| *(P i i+P j j-2*P i j))+ε) :
    (∑ i, ∑ j, |x i-x j|^3)/(n:ℝ)^2 ≤
      4*((305/224+7/(4*Real.sqrt n)+2/r)*h+Real.sqrt (8*B/n))+ε := by
  have hn' : 0 < (n:ℝ) := by positivity
  let α : ℝ := 305/224+7/(4*Real.sqrt n)+2/r
  let c (i : ι) := 2*r*(α+d i)
  have cut (A : Finset ι) (hA : Outer x m A) : energy (kernel P) (mark A) ≤ ∑ i ∈ A, c i := by
    have ha := hA.half hm₁ hm₂
    have hcap' : 2*(A.card:ℝ) ≤ n := by exact_mod_cast ha
    rw [kernel_energy hn P hsym hzero htr]
    simp only [c, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
    exact single_cut hn' hr (by positivity) hcap' (by positivity)
      (sum_nonneg fun i _ => hd i) (hpref A hA ha) (hcap A)
  have total : (∑ i, c i * |x i-m|) =
      2*r*(α*((n:ℝ)*h) + ∑ i, d i * |x i-m|) := by
    simp only [c, mul_assoc, add_mul, sum_add_distrib, ← mul_sum, hh]
  have hen := coarea x m (kernel P) c cut
  rw [total] at hen
  have h₂ := (median hn hn₀ x hx hx₂ hh hm₁ hm₂).2.2.2
  have err := linear_error hn' h₂ hd₂
  refine h₃.trans (add_le_add_left ?_ ε)
  change 2/(r*n) * energy (kernel P) x ≤ 4*(α*h+Real.sqrt (8*B/n))
  calc
    _ ≤ 2/(r*n)*(2*r*(α*((n:ℝ)*h)+∑ i, d i * |x i-m|)) :=
      mul_le_mul_of_nonneg_left hen (by positivity)
    _ = 4*(α*h+(∑ i, d i * |x i-m|)/(n:ℝ)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by gcongr) (by norm_num)

end A36.Cubic
