module

public import LeanPlayground.A36.Cubic.Kernel
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A sharp cubic moment bound in terms of mean absolute deviation

Compare the empirical distribution with a measure supported at the center
and at the two reciprocal deviations. The cubic potential of this measure
has a lower bound involving only the first two moments and the absolute
deviation. It attains the bound at each of the three comparison points.
-/

@[expose] public noncomputable section

namespace A36.Cubic

open Finset

private structure Weights (m h a : ℝ) where
  p : ℝ
  q : ℝ
  hp : 0 ≤ p
  hq : 0 ≤ q
  up : 2*p ≤ 1
  uq : 2*q ≤ 1
  left : 2*(a-m)*p = h-m
  right : 2*(a+m)*q = h+m
  ha : a*h = 1
  hm : |m| ≤ a

private theorem weights_exist {m h : ℝ} (hm : |m| ≤ h) (hpos : 0 < h) (h1 : h ≤ 1) :
    Nonempty (Weights m h (1/h)) := by
  have ha : 1/h*h = 1 := div_mul_cancel₀ _ hpos.ne'
  have ha1 : 1 ≤ 1/h := (le_div_iff₀ hpos).mpr (by simpa using h1)
  rcases h1.eq_or_lt with rfl|hlt
  · exact ⟨⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by norm_num,
      by ring, by ring, ha, hm.trans ha1⟩⟩
  have hm' : |m| < 1/h := (hm.trans_lt hlt).trans_le ha1
  have hl : 0 < 2*(1/h-m) := by linarith [(abs_lt.mp hm').2]
  have hr : 0 < 2*(1/h+m) := by linarith [(abs_lt.mp hm').1]
  refine ⟨⟨(h-m)/(2*(1/h-m)), (h+m)/(2*(1/h+m)), div_nonneg ?_ hl.le,
    div_nonneg ?_ hr.le, ?_, ?_, mul_div_cancel₀ _ hl.ne', mul_div_cancel₀ _ hr.ne',
    ha, hm'.le⟩⟩
  · linarith [(abs_le.mp hm).2]
  · linarith [(abs_le.mp hm).1]
  · rw [← mul_div_assoc, div_le_iff₀ hl]
    linarith
  · rw [← mul_div_assoc, div_le_iff₀ hr]
    linarith

variable {m h a : ℝ}

private def potential (w : Weights m h a) (x : ℝ) :=
  w.p * |x-a|^3 + w.q * |x+a|^3 + (1-w.p-w.q) * |x-m|^3

private def bound (m h a x : ℝ) :=
  a + (2*a+h)*x^2 + (1-a^2)*|x-m|

private theorem potential_right (w : Weights m h a) (x : ℝ) (hx : m ≤ x) :
    potential w x = bound m h a x + (1-2*w.p)*(x-m)*(x-a)^2 +
      2*w.p*max (x-a) 0 ^ 3 := by
  have he : |x-a|^3 = (a-x)^3 + 2*max (x-a) 0 ^ 3 := by
    rcases le_total x a with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
  unfold potential bound
  rw [he, abs_of_nonneg (show 0 ≤ x+a by linarith [(abs_le.mp w.hm).1]),
    abs_of_nonneg (sub_nonneg.mpr hx)]
  linear_combination
    (a^2-a*m-a*x-m^2+3*m*x-x^2)/2 * w.left +
    (a^2-a*m+3*a*x+m^2-3*m*x+3*x^2)/2 * w.right + (a-m+x) * w.ha

private def flip (w : Weights m h a) : Weights (-m) h a :=
  ⟨w.q, w.p, w.hq, w.hp, w.uq, w.up, by simpa only [sub_neg_eq_add] using w.right,
    by simpa only [← sub_eq_add_neg] using w.left, w.ha, by rw [abs_neg]; exact w.hm⟩

private theorem potential_flip (w : Weights m h a) (x : ℝ) :
    potential (flip w) (-x) = potential w x := by
  simp only [potential, flip, show -x-a = -(x+a) by ring,
    show -x+a = -(x-a) by ring, show -x - -m = -(x-m) by ring, abs_neg]
  ring

private theorem bound_flip (x : ℝ) : bound (-m) h a (-x) = bound m h a x := by
  unfold bound
  rw [show -x - -m = -(x-m) by ring, abs_neg, neg_sq]

private theorem majorization (w : Weights m h a) (x : ℝ) : bound m h a x ≤ potential w x := by
  have right {b : ℝ} (u : Weights b h a) (y : ℝ) (hy : b ≤ y) :
      bound b h a y ≤ potential u y := by
    rw [potential_right u y hy]
    exact le_trans (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr u.up) (sub_nonneg.mpr hy)) (sq_nonneg _)))
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg zero_le_two u.hp)
        (pow_nonneg (le_max_right _ _) _)))
  rcases le_total m x with h|h
  · exact right w x h
  · rw [← bound_flip, ← potential_flip]
    exact right _ _ (neg_le_neg h)

private theorem average_bound {ι : Type*} [Fintype ι] (a : ℝ) (ha : a*h = 1)
    (x p : ι → ℝ) (h₀ : ∑ i, p i = 1) (h₂ : ∑ i, p i * x i ^ 2 = 1)
    (h₃ : ∑ i, p i * |x i - m| = h) :
    ∑ i, p i * bound m h a (x i) = 2 * (h+a) := by
  simp only [bound, mul_add, sum_add_distrib, mul_left_comm (p _) (2*a+h),
    mul_left_comm (p _) (1-a^2), ← mul_sum, ← sum_mul, h₀, h₂, h₃]
  linear_combination -a * ha

private theorem model (w : Weights m h a) :
    ∃ y q : Fin 3 → ℝ, (∑ i, q i) = 1 ∧ (∑ i, q i*y i) = 0 ∧
      (∀ x, (∑ j, q j * |x-y j|^3) = potential w x) ∧
      (∑ i, q i * potential w (y i)) = 2 * (h+a) := by
  let y : Fin 3 → ℝ := ![a, -a, m]
  let q : Fin 3 → ℝ := ![w.p, w.q, 1-w.p-w.q]
  have h₀ : ∑ i, q i = 1 := by
    rw [Fin.sum_univ_three]
    change w.p + w.q + (1-w.p-w.q) = 1
    ring
  have h₁ : ∑ i, q i * y i = 0 := by
    rw [Fin.sum_univ_three]
    change w.p*a + w.q*(-a) + (1-w.p-w.q)*m = 0
    linear_combination w.left / 2 - w.right / 2
  have h₂ : ∑ i, q i * y i ^ 2 = 1 := by
    rw [Fin.sum_univ_three]
    change w.p*a^2 + w.q*(-a)^2 + (1-w.p-w.q)*m^2 = 1
    linear_combination (a+m)/2 * w.left + (a-m)/2 * w.right + w.ha
  have h₃ : ∑ i, q i * |y i - m| = h := by
    rw [Fin.sum_univ_three]
    change w.p*|a-m| + w.q*|-a-m| + (1-w.p-w.q)*|m-m| = h
    rw [abs_of_nonneg (sub_nonneg.mpr (abs_le.mp w.hm).2),
      abs_of_nonpos (sub_nonpos.mpr (abs_le.mp w.hm).1), sub_self, abs_zero]
    linear_combination w.left / 2 + w.right / 2
  have ht {b : ℝ} (u : Weights b h a) : potential u a = bound b h a a := by
    rw [potential_right u a (abs_le.mp u.hm).2]
    simp
  refine ⟨y, q, h₀, h₁, fun x => ?_, ?_⟩
  · rw [Fin.sum_univ_three]
    unfold potential
    rw [← sub_neg_eq_add x a]
    rfl
  · rw [← average_bound a w.ha y q h₀ h₂ h₃, Fin.sum_univ_three, Fin.sum_univ_three]
    have ht' : potential w (-a) = bound m h a (-a) := by
      rw [← potential_flip, ← bound_flip, neg_neg, ht]
    have ht'' : potential w m = bound m h a m := by
      rw [potential_right w m le_rfl, max_eq_right (sub_nonpos.mpr (abs_le.mp w.hm).2)]
      simp
    simp [y, ht w, ht', ht'']

/-- A sharp lower bound for the mean cubed pairwise distance on a
centered sample of unit variance. It suffices that the absolute deviation
about the chosen center is at most one. -/
theorem lower {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) (m h : ℝ)
    (hmean : ∑ i, x i = 0) (hvar : ∑ i, (x i)^2 = (Fintype.card ι : ℝ))
    (habs : ∑ i, |x i - m| = (Fintype.card ι : ℝ)*h) (hm : |m| ≤ h)
    (hpos : 0 < h) (h1 : h ≤ 1) :
    2 * (h + 1/h) ≤ (∑ i, ∑ j, |x i - x j|^3) / (Fintype.card ι : ℝ)^2 := by
  let n := (Fintype.card ι : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let p (_i : ι) := n⁻¹
  have h₀ : ∑ i, p i = 1 := by
    rw [show p = fun _ => n⁻¹ from rfl, sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn.ne'
  have h₁ : ∑ i, p i * x i = 0 := by
    unfold p
    rw [← mul_sum, hmean, mul_zero]
  have h₂ : ∑ i, p i * x i ^ 2 = 1 := by
    unfold p
    rw [← mul_sum, hvar]
    exact inv_mul_cancel₀ hn.ne'
  have h₃ : ∑ i, p i * |x i - m| = h := by
    unfold p
    rw [← mul_sum, habs, ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
  obtain ⟨w⟩ := weights_exist hm hpos h1
  obtain ⟨y,q,hq,hqy,hu,hy⟩ := model w
  have hcomp := compare_energy x p y q (h₀.trans hq.symm) (h₁.trans hqy.symm)
  have hup : 2 * (h + 1/h) ≤ ∑ i, p i * potential w (x i) := by
    rw [← average_bound _ w.ha x p h₀ h₂ h₃]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (majorization w _) (inv_nonneg.mpr hn.le)
  have hx : (∑ i, ∑ j, p i * p j * |x i - x j| ^ 3) =
      (∑ i, ∑ j, |x i - x j| ^ 3) / n^2 := by
    simp only [p, ← mul_sum, div_eq_mul_inv, sq, mul_inv_rev, mul_comm]
  simp_rw [hu] at hcomp
  rw [hy, hx] at hcomp
  linarith only [hcomp, hup]

end A36.Cubic
