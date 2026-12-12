module

public import LeanPlayground.A36.Cycle65.Interpolation
public import LeanPlayground.A36.Cycle65.Independent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # The coefficients of rows attaining the uncertainty bound

For maximal width eight, the nonzero rows have degree seven and
their leading coefficients are multiples of odd character differences.
For width nine the leading coefficients are constant or multiples
of even character sums. In either case the narrow modes separate
coefficients of the opposite parity by independence over the prime field.
-/

@[expose] public section

namespace A36.Cycle65

open FiveThree FiveRows Finset Polynomial

variable {K : Type*} [Field K] [CharP K 13] {w : K}
  {B : ZMod 5 → ZMod 13 → K} {a b c : ℕ}

noncomputable def cf (v : ZMod 13 → K) (k : ℕ) := (interpolant v).coeff k

def mode (w : K) (B : ZMod 5 → ZMod 13 → K) (l : ZMod 5) (j : ZMod 13) :=
  ∑ r, B r j * w ^ (l.val * r.val)

def Widths (w : K) (B : ZMod 5 → ZMod 13 → K) (a b c : ℕ) :=
  ∀ l : ZMod 5, (if l = 0 then a else if l = 1 ∨ l = 4 then b else c) =
    width (mode w B l)

omit [CharP K 13] in
private theorem comp_neg (P : K[X]) (k : ℕ) : (P.comp (-X)).coeff k =
    (-1) ^ k * P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, mul_add]
  | monomial n x =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, neg_pow,
      ← mul_assoc, ← show C ((-1 : K) ^ n) = (-1 : K[X]) ^ n by simp,
      ← map_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split
    · subst k; ring
    · simp

theorem cf_neg (v : ZMod 13 → K) (k : ℕ) :
    cf (fun j => v (-j)) k = (-1) ^ k * cf v k := by
  rw [cf, cf, interpolant_neg, comp_neg]

private theorem cf_mode_neg (hw : IsPrimitiveRoot w 5)
    (hs : ∀ r j, B (-r) (-j) = B r j) (l : ZMod 5) (k : ℕ) :
    cf (mode w B (-l)) k = (-1) ^ k * cf (mode w B l) k := by
  rw [← cf_neg]
  apply congrArg (fun v => cf v k)
  funext j
  unfold mode
  refine Fintype.sum_equiv (Equiv.neg (ZMod 5)) _ _ fun r => ?_
  rw [Equiv.neg_apply, hs, ← chi_mul hw, ← chi_mul hw, mul_neg, neg_mul]

private theorem inv_coeff (hw : IsPrimitiveRoot w 5) (r : ZMod 5) (k : ℕ) :
    5 * cf (B r) k = ∑ l, chi hw (l * -r) * cf (mode w B l) k := by
  have h := congrArg (fun P : K[X] => P.coeff k) (invert hw B r)
  unfold cf mode
  simpa only [chi_mul hw, finsetSum_coeff, coeff_C_mul] using h.symm

private theorem mode_width (hA : Widths w B a b c) {l : ZMod 5} {k : ℕ}
    (h : (if l = 0 then a else if l = 1 ∨ l = 4 then b else c) ≤ k) :
    cf (mode w B l) k = 0 := by
  rw [hA] at h
  exact not_ne_iff.mp fun hn => h.not_gt (coeff_lt_width _ _ hn)

theorem row_width (hw : IsPrimitiveRoot w 5) (hA : Widths w B a b c)
    (hbc : c ≤ b) (r : ZMod 5) : width (B r) ≤ max a b := by
  apply width_lt_of_coeffs
  intro k hk
  change cf (B r) k = 0
  apply (mul_eq_zero.mp (show 5 * cf (B r) k = 0 from ?_)).resolve_left five_ne
  rw [inv_coeff hw]
  refine sum_eq_zero fun l _ => ?_
  rw [mode_width hA (by split_ifs <;> omega), mul_zero]

private theorem high_coeff (hw : IsPrimitiveRoot w 5)
    (hs : ∀ r j, B (-r) (-j) = B r j) (hA : Widths w B a b c)
    (r : ZMod 5) (k : ℕ) (hk : c ≤ k) :
    5 * cf (B r) k = cf (mode w B 0) k +
      (chi hw (-r) + (-1)^k * chi hw r) * cf (mode w B 1) k := by
  rw [inv_coeff hw, show (univ : Finset (ZMod 5)) = {0,1,-1,2,-2} by decide,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton,
    mode_width hA (l := 2) (by simpa +decide using hk),
    mode_width hA (l := -2) (by simpa +decide using hk),
    cf_mode_neg hw hs 1, neg_mul, one_mul, zero_mul, AddChar.map_zero_eq_one, neg_neg]
  ring

private theorem low_even (hw : IsPrimitiveRoot w 5) (hs : ∀ r j, B (-r) (-j) = B r j)
    (hA : Widths w B a b c) (hz : ∀ j, B 0 j = 0) (k : ℕ) (he : Even k) (hk : min a c ≤ k) :
    (cf (B 1) k + cf (B 2) k = 0) ∨
    cosine hw 2 * cf (B 1) k + cosine hw 1 * cf (B 2) k = 0 := by
  have hs' (r : ZMod 5) : cf (B (-r)) k = cf (B r) k := by
    have he' : B (-r) = fun j => B r (-j) := funext fun j => by simpa using hs r (-j)
    rw [he', cf_neg, he.neg_one_pow, one_mul]
  have hz' : cf (B 0) k = 0 := by
    rw [show B 0 = 0 from funext hz]
    simp [cf, interpolant]
  have calc_mode (l : ZMod 5) :
      cf (mode w B l) k = cosine hw l * cf (B 1) k + cosine hw (l * 2) * cf (B 2) k := by
    unfold cf mode
    rw [interpolant_sum (fun r : ZMod 5 => w ^ (l.val * r.val)) B, finsetSum_coeff]
    simp only [coeff_C_mul, ← chi_mul hw]
    unfold cf at hs' hz'
    rw [show (univ : Finset (ZMod 5)) = {0,1,-1,2,-2} by decide,
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_singleton, hs', hs', hz', mul_neg, mul_neg, mul_one]
    unfold cosine
    ring
  rcases le_total a c with h|h
  · left
    have H := calc_mode 0
    rw [mode_width hA (by simp; omega), zero_mul, cosine, neg_zero, AddChar.map_zero_eq_one] at H
    apply (mul_eq_zero.mp (show (2 : K) * _ = 0 from ?_)).resolve_left two_ne
    linear_combination -H
  · right
    have H := calc_mode 2
    rw [mode_width hA (by simp +decide; omega), show (2 * 2 : ZMod 5) = -1 by decide,
      show cosine hw (-1) = cosine hw 1 by rw [cosine, cosine, neg_neg, add_comm]] at H
    exact H.symm

private theorem odd_coeff (hw : IsPrimitiveRoot w 5)
    (hs : ∀ r j, B (-r) (-j) = B r j) (hA : Widths w B a b c)
    (r : ZMod 5) (k : ℕ) (hk : c ≤ k) (ho : Odd k) :
    5 * cf (B r) k = -cf (mode w B 1) k * sine hw r := by
  have he := cf_mode_neg hw hs 0 k
  rw [neg_zero, ho.neg_one_pow] at he
  have h0 : cf (mode w B 0) k = 0 := by
    apply (mul_eq_zero.mp (show (2 : K) * _ = 0 from ?_)).resolve_left two_ne
    linear_combination he
  rw [high_coeff hw hs hA r k hk, h0, ho.neg_one_pow, sine]
  ring

theorem eight_coeff (hw : IsPrimitiveRoot w 5) (hs : ∀ r j, B (-r) (-j) = B r j)
    (hA : Widths w B a 8 c) (hz : ∀ j, B 0 j = 0)
    (ha : a ≤ 7) (hc : c ≤ 7) (h1 : weight (B 1) = 6) (h2 : weight (B 2) = 6)
    (k : ℕ) (he : Even k) (hk : min a c ≤ k) :
    cf (B 1) k = 0 ∧ cf (B 2) k = 0 := by
  have hwid (r) : width (B r) ≤ 8 := (row_width hw hA (by omega) r).trans (by omega)
  obtain ⟨x, hx⟩ := coeff_ratio (B 1) 8 (by decide) (hwid 1) h1.le k
  obtain ⟨y, hy⟩ := coeff_ratio (B 2) 8 (by decide) (hwid 2) h2.le k
  have hu (r) (d : ZMod 13) (hr : cf (B r) k = cf (B r) 7 * (d.val : K)) :
      5 * cf (B r) k = -cf (mode w B 1) 7 * sine hw r * (d.val : K) := by
    rw [hr, ← mul_assoc, odd_coeff hw hs hA r 7 hc (by decide)]
  have H := separate_even hw _ x y _ _ (hu 1 x hx) (hu 2 y hy) (by
    rcases low_even hw hs hA hz k he hk with h|h
    · left; linear_combination 5 * h
    · right; linear_combination 5 * h)
  exact ⟨(mul_eq_zero.mp H.1).resolve_left five_ne, (mul_eq_zero.mp H.2).resolve_left five_ne⟩

theorem nine_coeff (hw : IsPrimitiveRoot w 5) (hs : ∀ r j, B (-r) (-j) = B r j)
    (hA : Widths w B a b c) (hmax : max a b = 9) (hne : a ≠ b) (hbc : c ≤ b)
    (hc : c ≤ 3) (h1 : weight (B 1) = 5) (h2 : weight (B 2) = 5)
    (k : ℕ) (ho : Odd k) (hk : 3 ≤ k) :
    cf (B 1) k = 0 ∧ cf (B 2) k = 0 := by
  have hwid (r) : width (B r) ≤ 9 := (row_width hw hA hbc r).trans hmax.le
  obtain ⟨x, hx⟩ := coeff_ratio (B 1) 9 (by decide) (hwid 1) h1.le k
  obtain ⟨y, hy⟩ := coeff_ratio (B 2) 9 (by decide) (hwid 2) h2.le k
  have hu (r) (d : ZMod 13) (hr : cf (B r) k = cf (B r) 8 * (d.val : K)) :
      5 * cf (B r) k =
        (cf (mode w B 0) 8 + cf (mode w B 1) 8 * cosine hw r) * (d.val : K) := by
    rw [hr, ← mul_assoc, high_coeff hw hs hA r 8 (by omega), cosine]
    ring
  have hh : sine hw 2 * (5 * cf (B 1) k) - sine hw 1 * (5 * cf (B 2) k) = 0 := by
    rw [odd_coeff hw hs hA 1 k (by omega) ho, odd_coeff hw hs hA 2 k (by omega) ho]
    ring
  have H : 5 * cf (B 1) k = 0 ∧ 5 * cf (B 2) k = 0 := by
    rcases lt_or_gt_of_ne hne with h|h
    · apply separate_odd hw (cf (mode w B 1) 8) x y _ _ _ hh
      right
      rw [hu 1 x hx, hu 2 y hy, mode_width hA (l := 0) (k := 8) (by simp; omega), zero_add,
        zero_add]
      exact ⟨rfl,rfl⟩
    · apply separate_odd hw (cf (mode w B 0) 8) x y _ _ _ hh
      left
      rw [hu 1 x hx, hu 2 y hy, mode_width hA (l := 1) (k := 8) (by simp +decide; omega)]
      simp
  exact ⟨(mul_eq_zero.mp H.1).resolve_left five_ne, (mul_eq_zero.mp H.2).resolve_left five_ne⟩

end A36.Cycle65
