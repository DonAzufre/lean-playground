module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite coarea inequality at a median

For a weighted sum of pairwise absolute differences we need only test a
linear bound on the strict upper and lower level sets. Removing the lowest
positive layer reduces the support, even when several entries are tied.
-/

@[expose] public noncomputable section

namespace A36.Cubic

open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

/-- One side of a cut that does not cross the chosen center. -/
def Outer (x : ι → ℝ) (m : ℝ) (A : Finset ι) : Prop :=
  (∃ t : ℝ, m ≤ t ∧ A = univ.filter (fun i => t < x i)) ∨ ∃ t : ℝ, t ≤ m ∧ A = univ.filter (fun i => x i < t)

theorem Outer.half {x : ι → ℝ} {m : ℝ} {A : Finset ι} {n : ℕ}
    (hA : Outer x m A) (hm₁ : 2*#{i | m < x i} ≤ n) (hm₂ : 2*#{i | x i < m} ≤ n) :
    2*A.card ≤ n := by
  rcases hA with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) hm₁
    exact fun i hi => mem_filter.mpr ⟨mem_univ i, ht.trans_lt (mem_filter.mp hi).2⟩
  · refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) hm₂
    exact fun i hi => mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hi).2.trans_le ht⟩

/-- Indicator of a cut. -/
def mark (A : Finset ι) (i : ι) : ℝ := if i ∈ A then 1 else 0

theorem sum_mark (A : Finset ι) (f : ι → ℝ) : ∑ i, mark A i * f i = ∑ i ∈ A, f i := by
  simp [mark, ite_mul]

/-- The weight kernel may be signed. -/
def energy (K : ι → ι → ℝ) (x : ι → ℝ) : ℝ := ∑ i, ∑ j, |x i - x j| * K i j

private theorem positive_layers (K : ι → ι → ℝ) (c : ι → ℝ)
    (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hcut : ∀ t : ℝ, 0 ≤ t → energy K (mark {i | t < u i}) ≤ ∑ i ∈ univ.filter
      (fun i => t < u i), c i) :
    energy K u ≤ ∑ i, c i * u i := by
  induction hA : (univ.filter fun i => 0 < u i) using Finset.strongInductionOn generalizing u
    with | _ A ih
  have mem (j : ι) : j ∈ A ↔ 0 < u j := by simp [← hA]
  by_cases ha : A.Nonempty
  · obtain ⟨i, hi, hmin⟩ := A.exists_min_image u ha
    have hi' := (mem i).mp hi
    let v (j : ι) := max (u j - u i) 0
    have level (t : ℝ) (ht : 0 ≤ t) :
        (univ.filter fun j => t < v j) = (univ.filter fun j => t + u i < u j) := by
      ext j
      simp [v, lt_max_iff, not_lt.mpr ht, lt_sub_iff_add_lt]
    have sub : (univ.filter fun j => 0 < v j) ⊂ A := by
      rw [level 0 le_rfl, zero_add]
      refine ⟨fun j hj => (mem j).mpr (hi'.trans (mem_filter.mp hj).2), fun h => ?_⟩
      exact (lt_irrefl _) (mem_filter.mp (h hi)).2
    have hv := ih _ sub v (fun _ => le_max_right _ _) (by
      intro t ht
      rw [level t ht]
      exact hcut _ (add_nonneg ht hi'.le)) rfl
    have dec (j : ι) : u j = v j + u i * mark A j := by
      by_cases hj : j ∈ A
      · simp [mark, hj, v, max_eq_left (sub_nonneg.mpr (hmin j hj))]
      · have hz : u j = 0 := (not_lt.mp (mt (mem j).mpr hj)).antisymm (hu j)
        simp [mark, hj, v, hz, hi'.le]
    have ord (j k : ι) (hjk : u j ≤ u k) :
        |u j - u k| = |v j - v k| + u i * |mark A j - mark A k| := by
      have h₁ : v j ≤ v k := max_le_max (sub_le_sub_right hjk _) le_rfl
      have h₂ : mark A j ≤ mark A k := by
        by_cases hj : j ∈ A
        · have hk := (mem k).mpr (((mem j).mp hj).trans_le hjk)
          simp [mark, hj, hk]
        · simp [mark, hj]
          split <;> simp
      rw [abs_of_nonpos (sub_nonpos.mpr hjk), abs_of_nonpos (sub_nonpos.mpr h₁),
        abs_of_nonpos (sub_nonpos.mpr h₂)]
      linarith only [dec j, dec k]
    have pair (j k : ι) :
        |u j - u k| = |v j - v k| + u i * |mark A j - mark A k| := by
      rcases le_total (u j) (u k) with hjk | hkj
      · exact ord j k hjk
      · rw [abs_sub_comm, abs_sub_comm (v j), abs_sub_comm (mark A j)]
        exact ord k j hkj
    have en : energy K u = energy K v + u i * energy K (mark A) := by
      unfold energy
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      rw [pair, add_mul, mul_assoc]
    have lin : ∑ j, c j * u j = (∑ j, c j * v j) + u i * ∑ j ∈ A, c j := by
      rw [← sum_mark A c, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [dec j]
      ring
    have hc := hcut 0 le_rfl
    rw [hA] at hc
    rw [en, lin]
    exact add_le_add hv (mul_le_mul_of_nonneg_left hc hi'.le)
  · have hz (i : ι) : u i = 0 :=
      (not_lt.mp (fun h => ha ⟨i, (mem i).mpr h⟩)).antisymm (hu i)
    simp [energy, hz]

private theorem split_dist (a b m : ℝ) :
    |a - b| = |max (a-m) 0 - max (b-m) 0| + |max (m-a) 0 - max (m-b) 0| := by
  have dec (x : ℝ) : max (x-m) 0 - max (m-x) 0 = x-m := by
    rcases le_total x m with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr (max_le_max (sub_le_sub_right h m) le_rfl)),
      abs_of_nonneg (sub_nonneg.mpr (max_le_max (sub_le_sub_left h m) le_rfl))]
    linarith only [dec a, dec b]
  · rw [abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (max_le_max (sub_le_sub_right h m) le_rfl)),
      abs_of_nonpos (sub_nonpos.mpr (max_le_max (sub_le_sub_left h m) le_rfl))]
    linarith only [dec a, dec b]

/-- A bound on all outer cuts gives a bound for the entire weighted sum. -/
theorem coarea (x : ι → ℝ) (m : ℝ) (K : ι → ι → ℝ) (c : ι → ℝ)
    (hcut : ∀ A : Finset ι, Outer x m A → energy K (mark A) ≤ ∑ i ∈ A, c i) :
    energy K x ≤ ∑ i, c i * |x i - m| := by
  let u (i : ι) := max (x i - m) 0
  let v (i : ι) := max (m - x i) 0
  have hu : energy K u ≤ ∑ i, c i * u i := by
    apply positive_layers K c u (fun _ => le_max_right _ _)
    intro t ht
    apply hcut
    refine Or.inl ⟨t + m, le_add_of_nonneg_left ht, ?_⟩
    ext i
    simp [u, lt_max_iff, not_lt.mpr ht, lt_sub_iff_add_lt]
  have hv : energy K v ≤ ∑ i, c i * v i := by
    apply positive_layers K c v (fun _ => le_max_right _ _)
    intro t ht
    apply hcut
    refine Or.inr ⟨m - t, sub_le_self _ ht, ?_⟩
    ext i
    simp [v, lt_max_iff, not_lt.mpr ht, lt_sub_iff_add_lt, add_comm]
  have en : energy K x = energy K u + energy K v := by
    unfold energy
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [split_dist (x i) (x j) m, add_mul]
  rw [en]
  refine (add_le_add hu hv).trans_eq ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h := split_dist (x i) m m
  simp only [sub_self, max_self, sub_zero, abs_of_nonneg (le_max_right _ (0 : ℝ))] at h
  rw [h, mul_add]

end A36.Cubic
