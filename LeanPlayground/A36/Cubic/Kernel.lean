module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-!
# Conditional positivity of the cubic distance kernel

A signed measure of mass and first moment zero gives the same integral
against the two linear ramps at each threshold. The cubic distance
energy of the measure is therefore an integral of squares.
-/

@[expose] public section

namespace A36.Cubic

open Finset MeasureTheory intervalIntegral

private theorem ramp {x y a b : ℝ} (ha : a ≤ y) (hb : x ≤ b) (hab : a ≤ b) :
    (∫ t in a..b, 6 * max (x-t) 0 * max (t-y) 0) = max (x-y) 0 ^ 3 := by
  let g t := 6 * max (x-t) 0 * max (t-y) 0
  have hint (u v) : IntervalIntegrable g volume u v :=
    (show Continuous g by unfold g; fun_prop).intervalIntegrable _ _
  have outside (u v : ℝ) (huv : u ≤ v) (hz : v ≤ y ∨ x ≤ u ∨ x ≤ y) :
      (∫ t in u..v, g t) = 0 := by
    rw [← integral_zero (a := u) (b := v) (μ := volume)]
    apply integral_congr
    rw [Set.uIcc_of_le huv]
    intro t ht
    obtain ⟨h₁,h₂⟩ := ht
    unfold g
    have hxy : x ≤ t ∨ t ≤ y := by
      rcases hz with h|h|h
      · exact .inr (h₂.trans h)
      · exact .inl (h.trans h₁)
      · exact (le_total x t).imp_right (fun h' => h'.trans h)
    rcases hxy with h|h
    · rw [max_eq_right (sub_nonpos.mpr h), mul_zero, zero_mul]
    · rw [max_eq_right (sub_nonpos.mpr h), mul_zero]
  rcases le_total x y with h|h
  · rw [max_eq_right (sub_nonpos.mpr h), zero_pow (by decide : 3 ≠ 0)]
    exact outside a b hab (.inr (.inr h))
  change (∫ t in a..b, g t) = _
  rw [← integral_add_adjacent_intervals (hint a y) (hint y b),
    ← integral_add_adjacent_intervals (hint y x) (hint x b),
    outside a y ha (.inl le_rfl), outside x b hb (.inr (.inl le_rfl)),
    zero_add, add_zero, max_eq_left (sub_nonneg.mpr h)]
  let G t := (t-y)^2 * (3*(x-y) - 2*(t-y))
  have hd (t) (ht : t ∈ Set.uIcc y x) : HasDerivAt G (g t) t := by
    rw [Set.uIcc_of_le h] at ht
    have ht' := (hasDerivAt_id' t).sub_const y
    unfold g
    rw [max_eq_left (sub_nonneg.mpr ht.2), max_eq_left (sub_nonneg.mpr ht.1)]
    convert (ht'.pow 2).mul ((ht'.const_mul 2).const_sub (3*(x-y))) using 1
    dsimp
    ring
  rw [integral_eq_sub_of_hasDerivAt hd (hint y x)]
  unfold G
  ring

/-- The cubic distance energy is nonnegative for signed weights
of total mass zero and first moment zero. -/
theorem kernel {ι : Type*} [Fintype ι] (x w : ι → ℝ)
    (h₀ : ∑ i, w i = 0) (h₁ : ∑ i, w i * x i = 0) :
    0 ≤ ∑ i, ∑ j, w i * w j * |x i - x j| ^ 3 := by
  let a := ∑ i, |x i|
  have ha (i) : |x i| ≤ a := single_le_sum (f := fun i => |x i|)
    (fun i _ => abs_nonneg _) (mem_univ i)
  have hab : -a ≤ a := neg_le_self (sum_nonneg fun _ _ => abs_nonneg _)
  let g (i j : ι) (t : ℝ) := w i * w j * (6 * max (x i-t) 0 * max (t-x j) 0)
  have hpos : 0 ≤ ∫ t in (-a)..a, ∑ i, ∑ j, g i j t := by
    apply integral_nonneg hab
    intro t _
    have he : (∑ i, w i * max (x i-t) 0) = ∑ i, w i * max (t-x i) 0 := by
      rw [← sub_eq_zero, ← sum_sub_distrib]
      calc
        _ = ∑ i, (w i * x i - w i * t) := by
          apply sum_congr rfl
          intro i _
          rcases le_total t (x i) with h|h
          · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
            ring
          · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
            ring
        _ = 0 := by rw [sum_sub_distrib, h₁, ← sum_mul, h₀, zero_mul, sub_self]
    calc
      _ ≤ 6 * (∑ i, w i * max (x i-t) 0) * (∑ j, w j * max (t-x j) 0) := by
        rw [he, mul_assoc]
        exact mul_nonneg (by norm_num) (mul_self_nonneg _)
      _ = _ := by
        rw [mul_sum _ _ (6 : ℝ), sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by unfold g; ring
  have hc (i j) : Continuous (g i j) := by unfold g; fun_prop
  rw [integral_finsetSum (fun i _ =>
    (continuous_finsetSum _ fun j _ => hc i j).intervalIntegrable _ _)] at hpos
  have hk (i) : (∫ t in (-a)..a, ∑ j, g i j t) =
      ∑ j, w i * w j * max (x i - x j) 0 ^ 3 := by
    rw [integral_finsetSum (fun j _ => (hc i j).intervalIntegrable _ _)]
    refine sum_congr rfl fun j _ => ?_
    unfold g
    rw [intervalIntegral.integral_const_mul, ramp (abs_le.mp (ha j)).1 (abs_le.mp (ha i)).2 hab]
  simp_rw [hk] at hpos
  have split (u v : ℝ) : |u-v| ^ 3 = max (u-v) 0 ^ 3 + max (v-u) 0 ^ 3 := by
    rcases le_total u v with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr h),
        max_eq_left (sub_nonneg.mpr h), neg_sub]
      simp
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
        max_eq_left (sub_nonneg.mpr h)]
      simp
  simp_rw [split, mul_add, sum_add_distrib]
  refine add_nonneg hpos ?_
  rw [sum_comm]
  simpa only [mul_comm (w _) (w _)] using hpos


/-- Comparing two finite distributions with the same mass and mean. -/
theorem compare_energy {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x p : ι → ℝ) (y q : κ → ℝ) (h₀ : ∑ i, p i = ∑ j, q j)
    (h₁ : ∑ i, p i * x i = ∑ j, q j * y j) :
    2 * (∑ i, p i * (∑ j, q j * |x i - y j| ^ 3)) ≤
      (∑ i, ∑ j, p i * p j * |x i - x j| ^ 3) +
      (∑ i, q i * (∑ j, q j * |y i - y j| ^ 3)) := by
  let w := Sum.elim p (fun j => -q j)
  let z := Sum.elim x y
  have hk := kernel z w (by simp [w, Fintype.sum_sum_type, h₀])
    (by simp [w, z, Fintype.sum_sum_type, h₁])
  simp only [w, z, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_mul, mul_neg,
    sum_neg_distrib, sum_add_distrib] at hk
  have hsym : (∑ i, ∑ j, q i * p j * |y i - x j| ^ 3) =
      ∑ i, ∑ j, p i * q j * |x i - y j| ^ 3 := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [mul_comm (q _), abs_sub_comm]
  rw [hsym] at hk
  simp only [mul_sum _ _ (p _), mul_sum _ _ (q _), ← mul_assoc]
  rw [← sub_nonneg]
  convert hk using 1
  ring

end A36.Cubic
