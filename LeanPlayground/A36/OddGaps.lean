module

public import LeanPlayground.A36.Obstruction
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Tactic.Abel

/-!
# Irrational ratios for arbitrary triples on odd cycles

For any two distinct eigenvalues, `n² / (λa - λb)` is an algebraic integer.
Consequently, on an odd cycle, any rational ratio of nonzero gaps becomes
an odd integer after multiplication by `n²`. Splitting a gap into two
nonzero gaps would then express the odd integer `n²` as a sum of two odd
integers if their ratio to the original gap were rational.
-/

@[expose] public section

namespace A36

open Finset

variable {n : ℕ} [NeZero n]

private theorem character_pow_length (k : ZMod n) : character k ^ n = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    AddChar.map_zero_eq_one]

private theorem integral_character (k : ZMod n) : IsIntegral ℤ (character k) :=
  IsIntegral.of_pow (NeZero.pos n) (by rw [character_pow_length]; exact isIntegral_one)

/-- Summing the first `n` geometric partial sums clears the denominator `1 - ζ`. -/
private theorem integral_one_sub (k : ZMod n) :
    IsIntegral ℤ ((n : ℂ) / (1 - character k)) := by
  by_cases h : character k = 1
  · rw [h, sub_self, div_zero]
    exact isIntegral_zero
  have hs : ∑ i ∈ range n, character k ^ i = 0 := by
    rw [geom_sum_eq h, character_pow_length, sub_self, zero_div]
  have he : (∑ i ∈ range n, ∑ j ∈ range i, character k ^ j) =
      (n : ℂ) / (1 - character k) := by
    apply (eq_div_iff (sub_ne_zero.mpr (Ne.symm h))).mpr
    rw [Finset.sum_mul]
    simp_rw [geom_sum_mul_neg]
    rw [Finset.sum_sub_distrib, hs]
    simp
  rw [← he]
  exact IsIntegral.sum _ fun i _ => IsIntegral.sum _ fun j _ => (integral_character k).pow j

/-- The two factors arise from the two roots of unity in each eigenvalue. -/
private theorem gap_factorization (a b : ZMod n) :
    (eigenvalue a : ℂ) - eigenvalue b =
      character a * ((1 - character (b - a)) * (1 - character (-a - b))) := by
  rw [eigenvalue_eq, eigenvalue_eq, ← mul_assoc]
  simp only [mul_sub, sub_mul, mul_one, ← AddChar.map_add_eq_mul]
  rw [show a + (b - a) = b by abel, show a + (-a - b) = -b by abel,
    show b + (-a - b) = -a by abel]
  ring

/-- The denominator bound holds in all lengths, with Lean's convention `x / 0 = 0`. -/
theorem integral_scaled_inverse_gap (a b : ZMod n) :
    IsIntegral ℤ ((n : ℝ) ^ 2 / (eigenvalue a - eigenvalue b)) := by
  apply (isIntegral_algebraMap_iff (B := ℂ)).mp
  change IsIntegral ℤ (((n : ℝ) ^ 2 / (eigenvalue a - eigenvalue b) : ℝ) : ℂ)
  push_cast
  rw [gap_factorization, mul_comm (character a), ← div_div,
    div_eq_mul_inv _ (character a), ← AddChar.map_neg_eq_inv, sq, ← div_mul_div_comm]
  exact ((integral_one_sub _).mul (integral_one_sub _)).mul (integral_character _)

private theorem integral_scaled_ratio (a b c d : ZMod n) :
    IsIntegral ℤ ((n : ℝ) ^ 2 * ((eigenvalue a - eigenvalue b) /
      (eigenvalue c - eigenvalue d))) := by
  have hi (k : ZMod n) : IsIntegral ℤ (eigenvalue k) := by
    apply (isIntegral_algebraMap_iff (B := ℂ)).mp
    change IsIntegral ℤ (eigenvalue k : ℂ)
    rw [eigenvalue_eq]
    exact (integral_character k).add (integral_character (-k))
  rw [← mul_div_assoc, mul_comm, mul_div_assoc]
  exact ((hi a).sub (hi b)).mul (integral_scaled_inverse_gap c d)

/-- A rational ratio and its reciprocal both have denominator dividing `n²`.
The numerators in this representation multiply to `n⁴`, so both are odd. -/
private theorem odd_scaled_ratio (hn : Odd n) {a b c d : ZMod n}
    (hab : eigenvalue a ≠ eigenvalue b) (hcd : eigenvalue c ≠ eigenvalue d)
    {q : ℚ} (hq : (q : ℝ) = (eigenvalue a - eigenvalue b) / (eigenvalue c - eigenvalue d)) :
    ∃ m : ℤ, Odd m ∧ (m : ℝ) = (n : ℝ) ^ 2 *
      ((eigenvalue a - eigenvalue b) / (eigenvalue c - eigenvalue d)) := by
  obtain ⟨m, hm⟩ := (integral_scaled_ratio a b c d).mem_range_ratCast_iff.mp
    ⟨(n : ℚ) ^ 2 * q, by push_cast; rw [hq]⟩
  obtain ⟨l, hl⟩ := (integral_scaled_ratio c d a b).mem_range_ratCast_iff.mp
    ⟨(n : ℚ) ^ 2 * q⁻¹, by push_cast; rw [hq, inv_div]⟩
  have hprod : m * l = ((n : ℤ) ^ 2) ^ 2 := by
    rw [← Int.cast_inj (α := ℝ)]
    push_cast
    rw [hm, hl, mul_mul_mul_comm, div_mul_div_cancel₀ (sub_ne_zero.mpr hcd),
      div_self (sub_ne_zero.mpr hab), mul_one, sq ((n : ℝ) ^ 2)]
  have hodd : Odd (m * l) := hprod.symm ▸ ((Int.odd_natCast n).mpr hn).pow.pow
  exact ⟨m, (Int.odd_mul.mp hodd).1, hm⟩

/-- Any three distinct eigenvalues of an odd cycle are affinely independent over ℚ. -/
theorem irrational_gap_ratio_of_odd (hn : Odd n) {a b c : ZMod n}
    (hab : eigenvalue a ≠ eigenvalue b) (hac : eigenvalue a ≠ eigenvalue c)
    (hbc : eigenvalue b ≠ eigenvalue c) :
    Irrational ((eigenvalue a - eigenvalue c) / (eigenvalue a - eigenvalue b)) := by
  rintro ⟨q, hq⟩
  have hq' : ((1 - q : ℚ) : ℝ) = (eigenvalue c - eigenvalue b) /
      (eigenvalue a - eigenvalue b) := by
    rw [Rat.cast_sub, Rat.cast_one, hq, one_sub_div (sub_ne_zero.mpr hab)]
    congr 1
    abel
  obtain ⟨m, hm, em⟩ := odd_scaled_ratio hn hac hab hq
  obtain ⟨l, hl, el⟩ := odd_scaled_ratio hn hbc.symm hab hq'
  have hsum : m + l = (n : ℤ) ^ 2 := by
    rw [← Int.cast_inj (α := ℝ)]
    push_cast
    rw [em, el, ← mul_add, ← add_div, sub_add_sub_cancel,
      div_self (sub_ne_zero.mpr hab), mul_one]
  have hev : Even ((n : ℤ) ^ 2) := hsum ▸ hm.add_odd hl
  exact (Int.not_odd_iff_even.mpr hev) ((Int.odd_natCast n).mpr hn).pow

/-- On odd cycles any pair of root-of-unity ratios sharing a base phase
must involve a repeated eigenvalue, unless the time is zero. -/
theorem not_both_ratios_of_odd (hn : Odd n) {t : ℝ} (ht : t ≠ 0) {a b c : ZMod n}
    (hab : eigenvalue a ≠ eigenvalue b) (hac : eigenvalue a ≠ eigenvalue c)
    (hbc : eigenvalue b ≠ eigenvalue c) :
    ¬ (IsOfFinOrder (phase t a / phase t b) ∧ IsOfFinOrder (phase t a / phase t c)) :=
  not_both_ratios_of_irrational ht (irrational_gap_ratio_of_odd hn hab hac hbc)

end A36
