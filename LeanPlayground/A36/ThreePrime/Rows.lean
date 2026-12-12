module

public import LeanPlayground.A36.PrimePower.Sparse
public import LeanPlayground.A36.PrimePower.Support
public import LeanPlayground.A36.Weight
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Row bounds from three Fourier modes in characteristic `p`

The zero mode costs `a` coefficients and the other two cost `b`. In a
difference of rows the zero mode cancels, so only the second bound is needed.
-/

@[expose] public section

namespace A36.ThreePrime

open PrimePower Finset Polynomial

variable {K : Type*} [Field K] {p : ℕ} [NeZero p]

/-- A nonzero row with multiplicity at least `p - m` has weight at least `p + 1 - m`. -/
private theorem row_weight [CharP K p] {u : ZMod p → K} {m : ℕ}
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

private theorem orthogonal {w : K} (hw : IsPrimitiveRoot w 3) (r s : ZMod 3) :
    (∑ l : ZMod 3, w ^ (l.val * (-r).val) * w ^ (l.val * s.val)) =
      if s = r then 3 else 0 := by
  have hp (i : ℕ) : w ^ (i % 3) = w ^ i := by rw [hw.eq_orderOf, pow_mod_orderOf]
  have hm (l : ZMod 3) : w ^ (l.val * (-r).val) * w ^ (l.val * s.val) =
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
    _ = ∑ i ∈ range 3, (w ^ (s - r).val) ^ i := by
      refine sum_bij (fun j _ => j.val) (fun j _ => mem_range.mpr j.val_lt)
        (fun _ _ _ _ h => ZMod.val_injective _ h) ?_ (fun _ _ => rfl)
      exact fun i hi => ⟨↑i, mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hi)⟩
    _ = 0 := by
      rw [geom_sum_eq hne, ← pow_mul, Nat.mul_comm, pow_mul, hw.pow_eq_one, one_pow,
        sub_self, zero_div]

private theorem poly_sum (c : ZMod 3 → K) (f : ZMod 3 → ZMod p → K) :
    ∑ l, C (c l) * poly (f l) = poly (fun j => ∑ l, c l * f l j) := by
  simp only [poly, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- Invert the transform without dividing by three until after taking differences. -/
private theorem invert_modes {w : K} (hw : IsPrimitiveRoot w 3)
    (F : ZMod 3 → ZMod p → K) (r : ZMod 3) :
    (∑ l : ZMod 3, C (w ^ (l.val * (-r).val)) *
      poly (fun j => ∑ s : ZMod 3, F s j * w ^ (l.val * s.val))) =
      C (3 : K) * poly (F r) := by
  have he (j : ZMod p) : (∑ l : ZMod 3, w ^ (l.val * (-r).val) *
      ∑ s : ZMod 3, F s j * w ^ (l.val * s.val)) = 3 * F r j := by
    simp only [Finset.mul_sum, mul_left_comm (w ^ _) (F _ _)]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, orthogonal hw]
    simp [mul_ite, mul_comm]
  rw [poly_sum]
  simp_rw [he]
  simp only [poly, map_mul, Finset.mul_sum, mul_assoc]

/-- The shared zero mode drops out of any difference of rows. -/
theorem rows [Fact p.Prime] [CharP K p] (hp : 3 < p) (w : K) (hw : IsPrimitiveRoot w 3)
    (F : ZMod 3 → ZMod p → K) (a b : ℕ)
    (hd : ∀ l : ZMod 3, (X - 1) ^ (p - if l = 0 then a else b) ∣
      poly (fun j => ∑ r : ZMod 3, F r j * w ^ (l.val * r.val))) :
    (∀ r, (∃ j, F r j ≠ 0) → p + 1 ≤ weight (F r) + max a b) ∧
    (∀ r s, (∃ j, F r j ≠ F s j) → p + 1 ≤ weight (fun j => F r j - F s j) + b) := by
  have h3 : (3 : K) ≠ 0 := by
    have h := mt (CharP.cast_eq_zero_iff K p 3).mp (Nat.not_dvd_of_pos_of_lt (by decide) hp)
    simpa using h
  have hunit : IsUnit (C (3 : K)) := (isUnit_iff_ne_zero.mpr h3).map C
  constructor
  · intro r hr
    apply row_weight hr
    apply hunit.dvd_mul_left.mp
    rw [← invert_modes hw F r]
    refine Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right ?_ _
    refine (pow_dvd_pow _ ?_).trans (hd l)
    split <;> omega
  · rintro r s ⟨j, hj⟩
    apply row_weight ⟨j, sub_ne_zero.mpr hj⟩
    apply hunit.dvd_mul_left.mp
    have hsub : poly (fun i => F r i - F s i) = poly (F r) - poly (F s) := by
      simp only [poly, map_sub, sub_mul, Finset.sum_sub_distrib]
    rw [hsub, mul_sub, ← invert_modes hw F r, ← invert_modes hw F s, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun l _ => ?_
    by_cases hl : l = 0
    · simp [hl]
    · rw [← sub_mul]
      exact dvd_mul_of_dvd_right (by simpa only [ite_eq_right hl] using hd l) _

end A36.ThreePrime
