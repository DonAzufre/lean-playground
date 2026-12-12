module

public import LeanPlayground.A36.Flags.EfronStein
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# A second-order variance bound for cyclic factors

A nonconstant Fourier mode is either removed by at least two different
averages or survives the complementary average for the unique factor
that removes it. The complementary terms therefore upgrade the usual
Efron–Stein estimate to a bound for twice the variance.
-/

@[expose] public section

namespace A36.Flags

open Finset

variable {n : ℕ} [NeZero n]

/-- The averaging lengths `d` cover all nonconstant modes. For each index,
`e` divides every frequency surviving the averages at the other indices. -/
theorem anova_bound {ι : Type} [Fintype ι] (d e : ι → ℕ) [∀ i, NeZero (d i)] [∀ i, NeZero (e i)]
    (hd : ∀ i, d i ∣ n) (he : ∀ i, e i ∣ n)
    (hcover : ∀ j : ℕ, (∀ i, d i ∣ j) → n ∣ j)
    (hrest : ∀ (i : ι) (j : ℕ), (∀ k, k ≠ i → d k ∣ j) → e i ∣ j)
    (T : Finset (ZMod n)) :
    2 * ((T.card : ℝ) - (T.card : ℝ)^2 / n) ≤
      ∑ i, ((T.card : ℝ) - second (d i) T + second (e i) T - (T.card : ℝ)^2 / n) := by
  classical
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have hz : energy T 0 = ∑ j, if j = 0 then energy T j else 0 := by simp
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm, mul_sub, mul_div_cancel₀ _ hp.ne', ← total_energy, ← zero_energy, hz,
    ← sum_sub_distrib, mul_sum, mul_sum]
  simp_rw [mul_sub, mul_add, mul_sub, mul_div_cancel₀ _ hp.ne', ← total_energy,
    second_fourier (hd _), second_fourier (he _), ← sum_sub_distrib,
    ← sum_add_distrib, ← sum_sub_distrib]
  rw [sum_comm (γ := ι)]
  refine sum_le_sum fun j _ => ?_
  by_cases h : j = 0
  · simp [h]
  simp only [ite_eq_right h, mul_zero, sub_zero]
  have hE : 0 ≤ energy T j := sq_nonneg _
  let F (i : ι) := energy T j - (if d i ∣ j.val then energy T j else 0) +
    (if e i ∣ j.val then energy T j else 0)
  have hF (i) : 0 ≤ F i := by
    unfold F
    split_ifs <;> simp [hE, add_nonneg hE hE]
  have hv : ¬∀ i, d i ∣ j.val := fun ht => h ((ZMod.val_eq_zero j).mp
    (Nat.eq_zero_of_dvd_of_lt (hcover j.val ht) j.val_lt))
  obtain ⟨i, hi⟩ := not_forall.mp hv
  by_cases hr : ∀ k, k ≠ i → d k ∣ j.val
  · refine le_trans ?_ (single_le_sum (f := F) (fun k _ => hF k) (mem_univ i))
    simp only [F, ite_eq_right hi, ite_eq_left (hrest i _ hr), sub_zero, two_mul, le_refl]
  · obtain ⟨k,hk⟩ := not_forall.mp hr
    obtain ⟨hki, hdk⟩ := not_imp.mp hk
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ {k,i})
      (fun l _ _ => hF l))
    rw [sum_insert (by simp [hki]), sum_singleton, two_mul]
    have lower (l) (hl : ¬ d l ∣ j.val) : energy T j ≤ F l := by
      simp only [F, ite_eq_right hl, sub_zero]
      split <;> simp [hE]
    exact add_le_add (lower k hdk) (lower i hi)

/-- The four-factor estimate with each complementary length written
as a product of the other three factors. -/
theorem anova {a b c d : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero d]
    (hn : n = a*b*c*d) (hab : a.Coprime b) (hac : a.Coprime c) (had : a.Coprime d)
    (hbc : b.Coprime c) (hbd : b.Coprime d) (hcd : c.Coprime d)
    (T : Finset (ZMod n)) :
    let X := (T.card : ℝ)
    2*(X-X^2/n) ≤ (X-second a T + second (b*c*d) T - X^2/n) +
      (X-second b T + second (a*c*d) T - X^2/n) +
      (X-second c T + second (a*b*d) T - X^2/n) +
      (X-second d T + second (a*b*c) T - X^2/n) := by
  let D : Fin 4 → ℕ := ![a,b,c,d]
  let E : Fin 4 → ℕ := ![b*c*d,a*c*d,a*b*d,a*b*c]
  have : ∀ i, NeZero (D i) := fun i => by fin_cases i <;> simp [D] <;> infer_instance
  have : ∀ i, NeZero (E i) := fun i => by fin_cases i <;> simp [E] <;> infer_instance
  have hmul (i : Fin 4) : n = D i * E i := by
    rw [hn]
    fin_cases i <;> simp [D,E] <;> ring
  have hcover (j : ℕ) (h : ∀ i, D i ∣ j) : n ∣ j := by
    rw [hn]
    exact ((had.mul_left hbd).mul_left hcd).mul_dvd_of_dvd_of_dvd
      ((hac.mul_left hbc).mul_dvd_of_dvd_of_dvd
        (hab.mul_dvd_of_dvd_of_dvd (h 0) (h 1)) (h 2)) (h 3)
  have hrest (i : Fin 4) (j : ℕ) (h : ∀ k, k ≠ i → D k ∣ j) : E i ∣ j := by
    fin_cases i
    · exact (hbd.mul_left hcd).mul_dvd_of_dvd_of_dvd
        (hbc.mul_dvd_of_dvd_of_dvd (h 1 (by decide)) (h 2 (by decide))) (h 3 (by decide))
    · exact (had.mul_left hcd).mul_dvd_of_dvd_of_dvd
        (hac.mul_dvd_of_dvd_of_dvd (h 0 (by decide)) (h 2 (by decide))) (h 3 (by decide))
    · exact (had.mul_left hbd).mul_dvd_of_dvd_of_dvd
        (hab.mul_dvd_of_dvd_of_dvd (h 0 (by decide)) (h 1 (by decide))) (h 3 (by decide))
    · exact (hac.mul_left hbc).mul_dvd_of_dvd_of_dvd
        (hab.mul_dvd_of_dvd_of_dvd (h 0 (by decide)) (h 1 (by decide))) (h 2 (by decide))
  have H := anova_bound D E (fun i => ⟨_, hmul i⟩)
    (fun i => ⟨_, (hmul i).trans (Nat.mul_comm _ _)⟩) hcover hrest T
  rw [Fin.sum_univ_four] at H
  exact H

end A36.Flags
