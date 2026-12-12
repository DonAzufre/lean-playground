module

public import LeanPlayground.A36.PrimePower.Sparse
public import LeanPlayground.A36.PrimePower.Support
public import LeanPlayground.A36.Weight
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Row bounds from Fourier modes in characteristic `p`

A linear combination of rows inherits the multiplicity bound of the
modes it retains. For three rows, the zero mode costs `a` coefficients
and the other two cost `b`. In a difference of rows the zero mode cancels,
so only the second bound is needed.
-/

@[expose] public section

namespace A36.ThreePrime

open PrimePower Finset Polynomial

variable {K : Type*} [Field K] {p : ℕ} [NeZero p]

/-- A nonzero row with multiplicity at least `p - m` has weight at least `p + 1 - m`. -/
theorem row_weight [CharP K p] {u : ZMod p → K} {m : ℕ}
    (hu : ∃ j, u j ≠ 0) (hdiv : (X - 1) ^ (p - m) ∣ poly u) :
    p + 1 ≤ weight u + m := by
  classical
  obtain ⟨j, hj⟩ := hu
  have hpoly : poly u ≠ 0 := poly_ne_zero hj
  by_contra! hcard
  have hbound : weight u ≤ p - m := by omega
  apply sparse_not_dvd (p := p) (d := 1) (m := p - m) Nat.one_pos hpoly
    (by simpa using natDegree_poly_lt u) _ (by simpa using hdiv)
  intro r _
  refine le_trans ?_ hbound
  unfold weight
  refine card_le_card_of_injOn (fun i => (i : ZMod p)) ?_ ?_
  · intro i hi
    have hm := (mem_filter.mp hi).1
    have hlt := (le_natDegree_of_mem_supp _ hm).trans_lt (natDegree_poly_lt u)
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [← coeff_poly u (i : ZMod p), ZMod.val_natCast_of_lt hlt]
    exact mem_support_iff.mp hm
  · intro i hi k hk he
    apply_fun ZMod.val at he
    have hil := (le_natDegree_of_mem_supp _ (mem_filter.mp hi).1).trans_lt (natDegree_poly_lt u)
    have hkl := (le_natDegree_of_mem_supp _ (mem_filter.mp hk).1).trans_lt (natDegree_poly_lt u)
    rwa [ZMod.val_natCast_of_lt hil, ZMod.val_natCast_of_lt hkl] at he

variable {q : ℕ} [NeZero q]

private theorem orthogonal {w : K} (hw : IsPrimitiveRoot w q) (r s : ZMod q) :
    (∑ l : ZMod q, w ^ (l.val * (-r).val) * w ^ (l.val * s.val)) =
      if s = r then (q : K) else 0 := by
  have hp (i : ℕ) : w ^ (i % q) = w ^ i := by rw [hw.eq_orderOf, pow_mod_orderOf]
  have hm (l : ZMod q) : w ^ (l.val * (-r).val) * w ^ (l.val * s.val) =
      (w ^ (s - r).val) ^ l.val := by
    rw [← pow_add, ← Nat.mul_add, Nat.mul_comm l.val, pow_mul, sub_eq_add_neg,
      ZMod.val_add, Nat.add_comm (-r).val, hp]
  simp_rw [hm]
  by_cases hs : s = r
  · simp [hs, ZMod.card]
  rw [ite_eq_right hs]
  have hne : w ^ (s - r).val ≠ 1 := by
    rw [Ne, hw.pow_eq_one_iff_dvd, Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt (s - r).val_lt,
      ZMod.val_eq_zero, sub_eq_zero]
    exact hs
  calc
    _ = ∑ i ∈ range q, (w ^ (s - r).val) ^ i := by
      refine sum_bij (fun j _ => j.val) (fun j _ => mem_range.mpr j.val_lt)
        (fun _ _ _ _ h => ZMod.val_injective _ h) ?_ (fun _ _ => rfl)
      exact fun i hi => ⟨↑i, mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hi)⟩
    _ = 0 := by
      rw [geom_sum_eq hne, ← pow_mul, Nat.mul_comm, pow_mul, hw.pow_eq_one, one_pow,
        sub_self, zero_div]

private theorem poly_sum (c : ZMod q → K) (f : ZMod q → ZMod p → K) :
    ∑ l, C (c l) * poly (f l) = poly (fun j => ∑ l, c l * f l j) := by
  simp only [poly, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- Invert the transform without dividing by the group order until after taking differences. -/
private theorem invert_modes {w : K} (hw : IsPrimitiveRoot w q)
    (F : ZMod q → ZMod p → K) (r : ZMod q) :
    (∑ l : ZMod q, C (w ^ (l.val * (-r).val)) *
      poly (fun j => ∑ s : ZMod q, F s j * w ^ (l.val * s.val))) =
      C (q : K) * poly (F r) := by
  have he (j : ZMod p) : (∑ l : ZMod q, w ^ (l.val * (-r).val) *
      ∑ s : ZMod q, F s j * w ^ (l.val * s.val)) = q * F r j := by
    simp only [Finset.mul_sum, mul_left_comm (w ^ _) (F _ _)]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, orthogonal hw]
    simp [mul_ite, mul_comm]
  rw [poly_sum]
  simp_rw [he]
  simp only [poly, map_mul, Finset.mul_sum, mul_assoc]

/-- A combination of rows inherits the multiplicity bound of its surviving modes. -/
theorem combination {w : K} (hw : IsPrimitiveRoot w q) (hq : (q : K) ≠ 0)
    (B : ZMod q → ZMod p → K) (A : ZMod q → ℕ)
    (hd : ∀ l : ZMod q, (X - 1) ^ (p - A l) ∣
      poly (fun j => ∑ r : ZMod q, B r j * w ^ (l.val * r.val)))
    (c : ZMod q → K) (m : ℕ)
    (hc : ∀ l : ZMod q, m < A l → ∑ r : ZMod q, c r * w ^ (l.val * (-r).val) = 0) :
    (X - 1) ^ (p - m) ∣ poly (fun j => ∑ r : ZMod q, c r * B r j) := by
  have hunit : IsUnit (C (q : K)) := (isUnit_iff_ne_zero.mpr hq).map C
  apply hunit.dvd_mul_left.mp
  rw [← poly_sum c B, Finset.mul_sum]
  simp_rw [mul_left_comm (C (q : K)) (C (c _)), ← invert_modes hw B, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.dvd_sum fun l _ => ?_
  simp_rw [← mul_assoc, ← Finset.sum_mul, ← map_mul, ← map_sum]
  by_cases hl : m < A l
  · rw [hc l hl, map_zero, zero_mul]
    exact dvd_zero _
  · exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.sub_le_sub_left (not_lt.mp hl) p)).trans
      (hd l)) _

/-- The shared zero mode drops out of any difference of rows. -/
theorem rows [Fact p.Prime] [CharP K p] (hp : 3 < p) (w : K) (hw : IsPrimitiveRoot w 3)
    (F : ZMod 3 → ZMod p → K) (a b : ℕ)
    (hd : ∀ l : ZMod 3, (X - 1) ^ (p - if l = 0 then a else b) ∣
      poly (fun j => ∑ r : ZMod 3, F r j * w ^ (l.val * r.val))) :
    (∀ r, (∃ j, F r j ≠ 0) → p + 1 ≤ weight (F r) + max a b) ∧
    (∀ r s, (∃ j, F r j ≠ F s j) → p + 1 ≤ weight (fun j => F r j - F s j) + b) := by
  have h3 : ((3 : ℕ) : K) ≠ 0 :=
    mt (CharP.cast_eq_zero_iff K p 3).mp (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  let A (l : ZMod 3) := if l = 0 then a else b
  constructor
  · intro r hr
    apply row_weight hr
    let c (s : ZMod 3) : K := if s = r then 1 else 0
    have h := combination hw h3 F A hd c (max a b) (by
      intro l hl
      unfold A at hl
      split at hl <;> omega)
    simpa [c] using h
  · rintro r s ⟨j, hj⟩
    apply row_weight ⟨j, sub_ne_zero.mpr hj⟩
    let c (i : ZMod 3) : K := (if i = r then 1 else 0) - (if i = s then 1 else 0)
    have h := combination hw h3 F A hd c b (by
      intro l hl
      by_cases he : l = 0
      · simp [he, c, Finset.sum_sub_distrib]
      · simp [A, he] at hl)
    simpa [c, sub_mul, Finset.sum_sub_distrib] using h

end A36.ThreePrime
