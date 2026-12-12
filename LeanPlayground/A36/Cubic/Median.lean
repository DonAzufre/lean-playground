module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Absolute deviation about a median

For a finite sample of mean zero and variance one the mean absolute deviation
about any median is positive, lies between the median's magnitude and one,
and gives a bound on the second moment about that median.
-/

@[expose] public section

namespace A36.Cubic

open Finset

variable {ι : Type*} [Fintype ι] {n : ℕ}

private theorem deviation_nonneg (hn : Fintype.card ι = n) (x : ι → ℝ) (m : ℝ)
    (hm : 0 ≤ m) (hl : 2*#{i | x i < m} ≤ n) :
    ∑ i, |x i - m| ≤ ∑ i, |x i| := by
  calc
    _ ≤ ∑ i, (|x i| - m + if x i < m then 2*m else 0) := by
      refine sum_le_sum fun i _ => ?_
      split_ifs with hi
      · rw [abs_of_nonpos (sub_nonpos.mpr hi.le)]
        linarith [neg_le_abs (x i)]
      · rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hi)), add_zero]
        exact sub_le_sub (le_abs_self _) le_rfl
    _ ≤ ∑ i, |x i| := by
      rw [sum_add_distrib, ← sum_filter, sum_sub_distrib, sum_const, sum_const, card_univ,
        hn, nsmul_eq_mul, nsmul_eq_mul]
      have h : (2:ℝ) * ↑(#{i | x i < m}) ≤ n := by exact_mod_cast hl
      linarith [mul_le_mul_of_nonneg_right h hm]

/-- A median minimizes total absolute deviation, in particular against zero. -/
theorem deviation (hn : Fintype.card ι = n) (x : ι → ℝ) (m : ℝ)
    (hm₁ : 2*#{i | m < x i} ≤ n) (hm₂ : 2*#{i | x i < m} ≤ n) :
    ∑ i, |x i - m| ≤ ∑ i, |x i| := by
  rcases le_total 0 m with hm|hm
  · exact deviation_nonneg hn x m hm hm₂
  · have h := deviation_nonneg hn (fun i => -x i) (-m) (neg_nonneg.mpr hm)
      (by simpa using hm₁)
    simpa only [neg_sub_neg, abs_neg, abs_sub_comm m] using h

/-- Bounds about a median for centered data of unit variance. -/
theorem median (hn : Fintype.card ι = n) (hn₀ : 0 < n) (x : ι → ℝ) {m h : ℝ}
    (hx : ∑ i, x i = 0) (hx₂ : ∑ i, (x i)^2 = (n:ℝ))
    (hh : ∑ i, |x i - m| = (n:ℝ)*h)
    (hm₁ : 2*#{i | m < x i} ≤ n) (hm₂ : 2*#{i | x i < m} ≤ n) :
    |m| ≤ h ∧ 0 < h ∧ h ≤ 1 ∧ (∑ i, (x i-m)^2) ≤ 2*(n:ℝ) := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn₀
  have hm : |m| ≤ h := by
    have htri := abs_sum_le_sum_abs (fun i => x i - m) univ
    rw [sum_sub_distrib, hx, sum_const, card_univ, hn, nsmul_eq_mul, zero_sub,
      abs_neg, abs_mul, abs_of_nonneg hn'.le, hh] at htri
    exact le_of_mul_le_mul_left htri hn'
  have hpos : 0 < h := by
    by_contra! hnon
    have hm0 := abs_nonpos_iff.mp (hm.trans hnon)
    have h0 := hnon.antisymm ((abs_nonneg _).trans hm)
    rw [hm0, h0, mul_zero] at hh
    have hzero := (sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (x i - 0))).mp hh
    have hz (i : ι) : x i = 0 := by simpa using hzero i (mem_univ i)
    simp [hz] at hx₂
    exact hn'.ne hx₂
  have h1 : h ≤ 1 := by
    have hu : 2 * (∑ i, |x i|) ≤ ∑ i, ((x i)^2+1) := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      nlinarith [sq_nonneg (|x i|-1), sq_abs (x i)]
    rw [sum_add_distrib, hx₂, sum_const, card_univ, hn, nsmul_eq_mul, mul_one] at hu
    have hlow := deviation hn x m hm₁ hm₂
    rw [hh] at hlow
    apply le_of_mul_le_mul_left _ hn'
    linarith
  refine ⟨hm, hpos, h1, ?_⟩
  have hm2 : m^2 ≤ 1 := by nlinarith [sq_abs m, abs_nonneg m]
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, hx₂, ← sum_mul, ← mul_sum,
    hx, mul_zero, zero_mul, sub_zero, sum_const, card_univ, hn, nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hm2 hn'.le]

end A36.Cubic
