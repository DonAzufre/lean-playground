module

public import LeanPlayground.A36.Cycle35.Minor
public import LeanPlayground.A36.FiveRows.Width
public import LeanPlayground.A36.ThreePrime.Rows

/-!
# Bounds on unions of rows for five rows at a prime

A linear combination supported on the chosen rows cancels exactly the
excluded modes. There are two certificates that it is nonzero. A column
can occur in just one chosen row, or one surviving mode can have strictly
larger width than all the others.
-/

@[expose] public section

namespace A36.FiveRows

open PrimePower Finset Polynomial
open scoped Classical

variable {K : Type*} [Field K] {p : ℕ} [NeZero p] (w : K) (hw : IsPrimitiveRoot w 5)
    (B : ZMod 5 → ZMod p → K) (A : ZMod 5 → ℕ)
    (hA : ∀ l : ZMod 5, A l = width (fun j => ∑ r : ZMod 5, B r j * w ^ (l.val * r.val)))
    (I J : Finset (ZMod 5)) (hIJ : I.card = J.card + 1)

include hw hA in
private theorem unique_max (c : ZMod 5 → K)
    (hzero : ∀ l : ZMod 5, (∑ r, c r * w ^ (l.val * (-r).val)) = 0 ↔ l ∈ J)
    (hu : ∃ t ∉ J, 0 < A t ∧ ∀ l ∉ J, l ≠ t → A l < A t) :
    ∃ j, (∑ r, c r * B r j) ≠ 0 := by
  obtain ⟨t, ht, hpos, hlt⟩ := hu
  let v (l : ZMod 5) (j : ZMod p) := ∑ r : ZMod 5, B r j * w ^ (l.val * r.val)
  let d (l : ZMod 5) := ∑ r, c r * w ^ (l.val * (-r).val)
  by_contra! hall
  have hsum : (∑ l, C (d l) * poly (v l)) = 0 := by
    have he : (∑ r, C (c r) * poly (B r)) = poly (fun j => ∑ r, c r * B r j) := by
      simp only [poly, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    simp_rw [hall] at he
    rw [show poly (fun _ : ZMod p => (0 : K)) = 0 by simp [poly]] at he
    have h := congrArg (fun u => C ((5 : ℕ) : K) * u) he
    simp only [Finset.mul_sum, mul_zero] at h
    simp_rw [mul_left_comm (C ((5 : ℕ) : K)) (C (c _)), ← ThreePrime.invert_modes hw B,
      Finset.mul_sum] at h
    rw [Finset.sum_comm] at h
    simp_rw [← mul_assoc, ← Finset.sum_mul, ← map_mul, ← map_sum] at h
    exact h
  have hrest : (X - 1) ^ (p - (A t - 1)) ∣
      ∑ l ∈ univ.erase t, C (d l) * poly (v l) := by
    refine dvd_sum fun l hl => ?_
    by_cases hj : l ∈ J
    · rw [show d l = 0 from (hzero l).mpr hj, map_zero, zero_mul]
      exact dvd_zero _
    have := hlt l hj (mem_erase.mp hl).1
    apply dvd_mul_of_dvd_right
    apply (width_le_iff _ _).mp
    rw [show width (v l) = A l from (hA l).symm]
    omega
  rw [← sum_erase_add _ _ (mem_univ t)] at hsum
  rw [add_eq_zero_iff_eq_neg.mp hsum, dvd_neg] at hrest
  have unit : IsUnit (C (d t)) := (isUnit_iff_ne_zero.mpr (mt (hzero t).mp ht)).map C
  have hle := (width_le_iff (v t) (A t - 1)).mpr (unit.dvd_mul_left.mp hrest)
  rw [show width (v t) = A t from (hA t).symm] at hle
  omega

variable [CharP K p]

include hw hA hIJ in
private theorem rows_of_nonzero
    (hnz : ∀ c : ZMod 5 → K, (∀ r, c r ≠ 0 ↔ r ∈ I) →
      (∀ l : ZMod 5, (∑ r, c r * w ^ (l.val * (-r).val)) = 0 ↔ l ∈ J) →
      ∃ j, (∑ r, c r * B r j) ≠ 0)
    (m : ℕ) (hb : ∀ l ∉ J, A l ≤ m) :
    p + 1 ≤ #{j | ∃ r ∈ I, B r j ≠ 0} + m := by
  obtain ⟨c, hc, hzero⟩ := Cycle35.exists_exact_neg_full hw I J hIJ
  have hdiv : (X - 1) ^ (p - m) ∣ poly (fun j => ∑ r, c r * B r j) := by
    refine ThreePrime.combination hw hw.neZero'.out B A ?_ c m ?_
    · exact fun l => (width_le_iff _ _).mp (hA l).ge
    · intro l hl
      exact (hzero l).mpr (by_contra fun h => hl.not_ge (hb l h))
  refine (ThreePrime.row_weight (hnz c hc hzero) hdiv).trans (Nat.add_le_add_right ?_ _)
  apply card_le_card
  intro j hj
  obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero (mem_filter.mp hj).2
  exact mem_filter.mpr ⟨mem_univ _, r, (hc r).mp (left_ne_zero_of_mul hr),
    right_ne_zero_of_mul hr⟩

include hw hA hIJ in
/-- A singleton column prevents cancellation in the selected rows. -/
theorem rows
    (hs : ∃ j, ∃ r ∈ I, B r j ≠ 0 ∧ ∀ s ∈ I, B s j ≠ 0 → s = r)
    (m : ℕ) (hb : ∀ l ∉ J, A l ≤ m) :
    p + 1 ≤ #{j | ∃ r ∈ I, B r j ≠ 0} + m := by
  refine rows_of_nonzero w hw B A hA I J hIJ ?_ m hb
  intro c hc _
  obtain ⟨j, r, hr, hrj, hall⟩ := hs
  refine ⟨j, ?_⟩
  rw [Finset.sum_eq_single_of_mem r (mem_univ _)]
  · exact mul_ne_zero ((hc r).mpr hr) hrj
  intro s _ hne
  by_contra h
  exact hne (hall s ((hc s).mp (left_ne_zero_of_mul h)) (right_ne_zero_of_mul h))

include hw hA hIJ in
/-- A unique surviving mode of largest positive width prevents cancellation
even when no column occurs just once. -/
theorem rows_strong
    (hu : ∃ t ∉ J, 0 < A t ∧ ∀ l ∉ J, l ≠ t → A l < A t)
    (m : ℕ) (hb : ∀ l ∉ J, A l ≤ m) :
    p + 1 ≤ #{j | ∃ r ∈ I, B r j ≠ 0} + m :=
  rows_of_nonzero w hw B A hA I J hIJ (fun c _ h => unique_max w hw B A hA J c h hu) m hb

end A36.FiveRows
