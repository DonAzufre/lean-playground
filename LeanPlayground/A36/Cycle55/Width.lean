module

public import LeanPlayground.A36.PrimePower.Convolution
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.CharP.Lemmas

/-!
# Fourier widths in characteristic eleven

The width of a row is the complement of the order of vanishing of
its coefficient polynomial at one. In characteristic eleven, taking
a cyclic first difference lowers positive width by exactly one.
Reflection reverses the sign of a first difference, so a nonzero even
row has odd width.
-/

@[expose] public section

namespace A36.Cycle55

open Finset Polynomial PrimePower

variable {K : Type*} [Field K]

/-- The zero polynomial has width zero by convention. -/
noncomputable def width (v : ZMod 11 → K) : ℕ := by
  classical
  exact if poly v = 0 then 0 else 11 - (poly v).rootMultiplicity 1

theorem width_le (v : ZMod 11 → K) : width v ≤ 11 := by
  unfold width
  split <;> omega

theorem width_le_iff (v : ZMod 11 → K) (m : ℕ) :
    width v ≤ m ↔ (X - 1) ^ (11 - m) ∣ poly v := by
  classical
  unfold width
  split
  · rename_i h
    simp [h]
  · rename_i h
    rw [← C_1, ← le_rootMultiplicity_iff h]
    omega

theorem width_zero_iff (v : ZMod 11 → K) : width v = 0 ↔ ∀ j, v j = 0 := by
  constructor
  · intro h j
    have hd := (width_le_iff v 0).mp h.le
    have hp : poly v = 0 := by
      by_contra hn
      have hdeg := natDegree_le_of_dvd hd hn
      rw [natDegree_pow, ← C_1, natDegree_X_sub_C] at hdeg
      exact (natDegree_poly_lt v).not_ge (by simpa using hdeg)
    rw [← coeff_poly v j, hp, coeff_zero]
  · intro h
    simp [width, poly, h]

variable [CharP K 11]

private def diff (v : ZMod 11 → K) (j : ZMod 11) := v (j - 1) - v j

private theorem dvd_diff (v : ZMod 11 → K) :
    (X - 1) ^ 11 ∣ (X - 1) * poly v - poly (diff v) := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let e : ZMod 11 → K := fun j => if j = 1 then 1 else 0
  have hp : poly e = X := by simp [poly, e, ite_mul, show (1 : ZMod 11).val = 1 by decide]
  have hc (r : ZMod 11) : ∑ j, v (j + r) * e (-j) = v (r - 1) := by
    simp only [e, neg_eq_iff_eq_neg, mul_ite, mul_one, mul_zero, sum_ite_eq',
      mem_univ, ite_true, sub_eq_add_neg]
    rw [add_comm]
  have hs : poly (diff v) = poly (fun r => v (r - 1)) - poly v := by
    simp only [poly, diff, map_sub, sub_mul, sum_sub_distrib]
  have h := dvd_poly_mul_sub v e
  simp_rw [hp, hc] at h
  rw [sub_pow_char, one_pow, hs, sub_mul, one_mul, sub_sub_sub_cancel_right, mul_comm]
  exact h

private theorem width_diff (v : ZMod 11 → K) : width (diff v) = width v - 1 := by
  have h (m : ℕ) : width (diff v) ≤ m ↔ width v - 1 ≤ m := by
    rw [Nat.sub_le_iff_le_add, width_le_iff, width_le_iff,
      ← dvd_iff_dvd_of_dvd_sub ((pow_dvd_pow _ (Nat.sub_le 11 m)).trans (dvd_diff v))]
    by_cases hm : m < 11
    · rw [show 11 - m = 11 - (m + 1) + 1 by omega, pow_succ',
        mul_dvd_mul_iff_left (by simpa using X_sub_C_ne_zero (1 : K))]
    · simp [show 11 - m = 0 by omega, show 11 - (m + 1) = 0 by omega]
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

private theorem constant_of_width_le_one (v : ZMod 11 → K) (h : width v ≤ 1) (j : ZMod 11) :
    v j = v 0 := by
  have h0 := (width_zero_iff (diff v)).mp (by rw [width_diff, Nat.sub_eq_zero_of_le h])
  have hs (n : ℕ) : v n = v 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← sub_eq_zero.mp (h0 ↑(n+1 : ℕ)), Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ih]
  simpa using hs j.val

theorem width_one_iff (v : ZMod 11 → K) :
    width v = 1 ↔ ∃ x, x ≠ 0 ∧ ∀ j, v j = x := by
  constructor
  · intro h
    have he := constant_of_width_le_one v h.le
    exact ⟨v 0, fun hv => (by omega : width v ≠ 0)
      ((width_zero_iff v).mpr (fun j => (he j).trans hv)), he⟩
  · rintro ⟨x, hx, h⟩
    have hp : width v ≠ 0 := fun he => hx ((h 0).symm.trans ((width_zero_iff v).mp he 0))
    have hd := (width_zero_iff (diff v)).mpr (by simp [diff, h])
    rw [width_diff] at hd
    omega

omit [CharP K 11] in
private theorem diff_reflect (v : ZMod 11 → K) (a : ZMod 11) (c : K) :
    diff (fun j => c * v (a - j)) = fun j => -c * diff v (a + 1 - j) := by
  funext j
  simp only [diff, sub_sub_eq_add_sub, show a + 1 - j - 1 = a - j by
    rw [sub_right_comm, add_sub_cancel_right], neg_mul, ← mul_neg, neg_sub, ← mul_sub]

private theorem width_reflect (v : ZMod 11 → K) (a : ZMod 11) (c : K) (hc : c ≠ 0) :
    width (fun j => c * v (a - j)) = width v := by
  generalize hd : width v = d
  induction d generalizing v a c with
  | zero =>
    rw [width_zero_iff] at hd ⊢
    simp [hd]
  | succ d ih =>
    have h : width (fun j => c * v (a - j)) ≠ 0 := by
      intro h0
      have hv : width v = 0 := (width_zero_iff v).mpr fun j => by
        have hj := (width_zero_iff _).mp h0 (a - j)
        simpa [hc] using hj
      omega
    have he := width_diff (fun j => c * v (a - j))
    rw [diff_reflect, ih (diff v) (a + 1) (-c) (neg_ne_zero.mpr hc)
      (by rw [width_diff, hd, Nat.succ_sub_one])] at he
    omega

theorem width_neg (v : ZMod 11 → K) : width (fun j => v (-j)) = width v := by
  simpa only [zero_sub, one_mul] using width_reflect v 0 1 one_ne_zero

private theorem sign_of_reflection (v : ZMod 11 → K) (a : ZMod 11) (c : K) (m : ℕ)
    (hd : width v = m + 1) (hs : v = fun j => c * v (a - j)) : c = (-1) ^ m := by
  induction m generalizing v a c with
  | zero =>
    obtain ⟨x, hx, hv⟩ := (width_one_iff v).mp hd
    have h0 := congrFun hs 0
    simp only [hv] at h0
    exact mul_right_cancel₀ hx (by rw [pow_zero, one_mul, ← h0])
  | succ m ih =>
    have h := congrArg diff hs
    rw [diff_reflect] at h
    have he := ih (diff v) (a + 1) (-c) (by rw [width_diff, hd]; omega) h
    rw [pow_succ, ← he, mul_neg_one, neg_neg]

theorem width_odd (v : ZMod 11 → K) (h : ∀ j, v (-j) = v j) :
    width v = 0 ∨ Odd (width v) := by
  cases hd : width v with
  | zero => exact Or.inl rfl
  | succ m =>
    right
    rw [Nat.odd_add_one]
    intro hm
    have he := sign_of_reflection v 0 1 m hd (by funext j; simp [h])
    rw [hm.neg_one_pow] at he
    have h2 : (2 : K) ≠ 0 := by
      exact_mod_cast (mt (CharP.cast_eq_zero_iff K 11 2).mp (by decide : ¬ 11 ∣ 2))
    exact h2 (by rw [← one_add_one_eq_two, ← eq_neg_iff_add_eq_zero]; exact he)

end A36.Cycle55
