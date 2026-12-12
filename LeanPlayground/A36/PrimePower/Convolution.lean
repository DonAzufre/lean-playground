module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.ZMod.Basic

/-!
# Cyclic convolution as polynomial multiplication

For a function on a finite cycle, use the representatives `0, …, n-1` as exponents.
Multiplication modulo `X^n - 1` then computes cyclic convolution over any commutative ring.
-/

@[expose] public section

namespace A36.PrimePower

open Polynomial

variable {K : Type*} [CommRing K] {n : ℕ} [NeZero n]

/-- The polynomial with coefficients in cyclic order. -/
noncomputable def poly (f : ZMod n → K) : K[X] :=
  ∑ j : ZMod n, C (f j) * X ^ j.val

@[simp] theorem coeff_poly (f : ZMod n → K) (j : ZMod n) :
    (poly f).coeff j.val = f j := by
  simp [poly, (ZMod.val_injective n).eq_iff]

theorem natDegree_poly_lt (f : ZMod n → K) : (poly f).natDegree < n := by
  refine lt_of_le_of_lt (b := n - 1) ?_ (Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one)
  unfold poly
  exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt (ZMod.val_lt j))

private theorem dvd_wrap (a b : ZMod n) :
    (X : K[X]) ^ n - 1 ∣ X ^ a.val * X ^ b.val - X ^ (a + b).val := by
  let k := a.val + b.val
  have h := dvd_mul_of_dvd_right (pow_one_sub_dvd_pow_mul_sub_one (X : K[X]) n (k / n))
    (X ^ (k % n))
  rw [mul_sub, ← pow_add, Nat.mod_add_div, mul_one] at h
  rw [← pow_add, ZMod.val_add]
  exact h

/-- Group all pairs of exponents by their sum in `ZMod n`. -/
private theorem poly_mul (f g : ZMod n → K) :
    poly f * poly g =
      ∑ r, ∑ j, C (f (j + r) * g (-j)) * (X ^ (j + r).val * X ^ (-j).val) := by
  unfold poly
  rw [Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ fun j => ?_
  rw [Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.addLeft j) _ _ fun r => ?_
  rw [map_mul, mul_mul_mul_comm]
  rfl

/-- Polynomial multiplication agrees with cyclic convolution modulo `X^n - 1`. -/
theorem dvd_poly_mul_sub (f g : ZMod n → K) :
    X ^ n - 1 ∣ poly f * poly g - poly (fun r => ∑ j, f (j + r) * g (-j)) := by
  rw [poly_mul, poly, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun r _ => ?_
  rw [map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _ => ?_
  rw [← mul_sub]
  apply dvd_mul_of_dvd_right
  simpa only [add_right_comm j r (-j), add_neg_cancel, zero_add] using
    (dvd_wrap (K := K) (j + r) (-j))

/-- Vanishing cyclic convolution forces divisibility by the full cycle polynomial. -/
theorem dvd_poly_mul (f g : ZMod n → K) (h : ∀ r, ∑ j, f (j + r) * g (-j) = 0) :
    X ^ n - 1 ∣ poly f * poly g := by
  have hzero : poly (fun r => ∑ j, f (j + r) * g (-j)) = 0 := by
    simp [poly, h]
  simpa only [hzero, sub_zero] using dvd_poly_mul_sub f g

end A36.PrimePower
