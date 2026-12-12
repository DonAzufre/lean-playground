module

public import LeanPlayground.A36.Obstruction
import Mathlib.RingTheory.RootsOfUnity.Minpoly

/-!
# Adjacent spectral gaps on an odd cycle

Squaring a primitive root preserves its minimal polynomial when the
order is odd. Under this substitution each eigenvalue becomes its
square minus two. A rational proportionality of gaps therefore implies
equality of the corresponding endpoint sums. These sums are strictly
decreasing on the first half of the cycle.
-/

@[expose] public section

namespace A36.Tangent

open Polynomial Real

variable {n : ℕ} [NeZero n]

private theorem decreasing {i j : ℕ} (hij : i < j) (hj : j ≤ n / 2) :
    eigenvalue (j : ZMod n) < eigenvalue (i : ZMod n) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hmem (k : ℕ) (hk : k ≤ n / 2) : 2 * π * k / n ∈ Set.Icc (0 : ℝ) π := by
    refine ⟨by positivity, (div_le_iff₀ hn).mpr ?_⟩
    rw [mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : 2 * k ≤ n)) pi_pos.le
  rw [eigenvalue, eigenvalue, ZMod.val_natCast_of_lt (by omega : j < n),
    ZMod.val_natCast_of_lt (by omega : i < n)]
  exact mul_lt_mul_of_pos_left (strictAntiOn_cos (hmem i (by omega)) (hmem j hj)
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by exact_mod_cast hij)
      (by positivity)) hn)) (by positivity)

private theorem square_relation (hn : Odd n) (a b c d : ZMod n) (q : ℚ)
    (he : eigenvalue a - eigenvalue b = q * (eigenvalue c - eigenvalue d)) :
    eigenvalue a ^ 2 - eigenvalue b ^ 2 = q * (eigenvalue c ^ 2 - eigenvalue d ^ 2) := by
  let ζ := character (1 : ZMod n)
  have hp (k : ℕ) : ζ ^ k = character (k : ZMod n) := by
    rw [show ζ = character (1 : ZMod n) from rfl, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      mul_one]
  have hζ : IsPrimitiveRoot ζ n := by
    refine ⟨by rw [hp, ZMod.natCast_self, AddChar.map_zero_eq_one], ?_⟩
    exact fun k h => (ZMod.natCast_eq_zero_iff k n).mp
      ((character_eq_one_iff _).mp ((hp k).symm.trans h))
  have hs := hζ.pow_of_coprime 2 (Nat.coprime_two_left.mpr hn)
  have hmin : minpoly ℚ ζ = minpoly ℚ (ζ ^ 2) := by
    let : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (hζ.isIntegral (NeZero.pos n)),
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (hs.isIntegral (NeZero.pos n)),
      hζ.minpoly_eq_pow_coprime (Nat.coprime_two_left.mpr hn)]
  let P (i : ZMod n) : ℚ[X] := X ^ i.val + X ^ (-i).val
  have hP (i : ZMod n) : aeval ζ (P i) = (eigenvalue i : ℂ) := by
    simp only [P, map_add, map_pow, aeval_X, hp, ZMod.natCast_zmod_val, eigenvalue_eq]
  have hQ (i : ZMod n) : aeval (ζ ^ 2) (P i) = (eigenvalue i : ℂ) ^ 2 - 2 := by
    have hm : character i * character (-i) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    have hr (k : ℕ) : (ζ ^ 2) ^ k = character (k : ZMod n) ^ 2 := by
      rw [← hp, ← pow_mul, ← pow_mul, Nat.mul_comm]
    simp only [P, map_add, map_pow, aeval_X, hr, ZMod.natCast_zmod_val, eigenvalue_eq]
    rw [add_sq, mul_assoc 2, hm]
    ring
  let R := (P a - P b) - C q * (P c - P d)
  have hzero : aeval ζ R = 0 := by
    simp only [R, map_sub, map_mul, hP, aeval_C, show algebraMap ℚ ℂ q = (q : ℂ) by rfl]
    exact sub_eq_zero.mpr (by exact_mod_cast he)
  have hd := minpoly.dvd ℚ ζ hzero
  rw [hmin] at hd
  have hz := map_dvd (aeval (ζ ^ 2)) hd
  rw [minpoly.aeval, zero_dvd_iff] at hz
  simp only [R, map_sub, map_mul, hQ, aeval_C, show algebraMap ℚ ℂ q = (q : ℂ) by rfl,
    sub_sub_sub_cancel_right, sub_eq_zero] at hz
  exact_mod_cast hz

/-- Two adjacent gaps in the decreasing half of the spectrum can have
rational ratio only if they are the very same gap. -/
theorem adjacent_ratio (hn : Odd n) (i : ℕ) (hi : i < n / 2) (j : ℕ) (hj : j < n / 2)
    (q : ℚ) (hq : (eigenvalue (i : ZMod n) - eigenvalue (n := n) ↑(i + 1 : ℕ)) /
      (eigenvalue (j : ZMod n) - eigenvalue (n := n) ↑(j + 1 : ℕ)) = (q : ℝ)) :
    i = j := by
  have hj' := sub_ne_zero.mpr (decreasing (Nat.lt_succ_self j) hj).ne'
  have hi' := sub_ne_zero.mpr (decreasing (Nat.lt_succ_self i) hi).ne'
  have h := (div_eq_iff hj').mp hq
  have hs := square_relation hn _ _ _ _ q h
  rw [sq_sub_sq, sq_sub_sq, mul_left_comm (q : ℝ), ← h] at hs
  have he := mul_right_cancel₀ hi' hs
  rcases lt_trichotomy i j with hlt|heq|hgt
  · exact (add_lt_add (decreasing hlt hj.le) (decreasing (Nat.succ_lt_succ hlt) hj)).ne'
      he |>.elim
  · exact heq
  · exact (add_lt_add (decreasing hgt hi.le) (decreasing (Nat.succ_lt_succ hgt) hi)).ne
      he |>.elim

/-- At nonzero time at most one edge of the folded path can have equal
squared phases at its endpoints. -/
theorem distinct_adjacent (hn : Odd n) {t : ℝ} (ht : t ≠ 0)
    (i : ℕ) (hi : i < n / 2) (j : ℕ) (hj : j < n / 2)
    (he : phase (n := n) t ↑i ^ 2 = phase (n := n) t ↑(i + 1 : ℕ) ^ 2)
    (hf : phase (n := n) t ↑j ^ 2 = phase (n := n) t ↑(j + 1 : ℕ) ^ 2) :
    i = j := by
  have finite (a b : ZMod n) (h : phase t a ^ 2 = phase t b ^ 2) :
      IsOfFinOrder (phase t a / phase t b) := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, ?_⟩
    rw [div_pow, h, div_self (pow_ne_zero _ (phase_ne_zero t b))]
  obtain ⟨p, hp⟩ := rational_turns_of_ratio (finite _ _ he)
  obtain ⟨q, hq⟩ := rational_turns_of_ratio (finite _ _ hf)
  apply adjacent_ratio hn i hi j hj (p / q)
  rw [Rat.cast_div, ← mul_div_mul_left _ _ ht, mul_sub, mul_sub, hp, hq,
    mul_div_mul_right _ _ (mul_ne_zero two_ne_zero pi_ne_zero)]

end A36.Tangent
