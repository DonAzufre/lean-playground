module

public import LeanPlayground.A36.Ramanujan.Bound
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairing reflected entries of the Ramanujan kernel

The absolute mass equals the number of squarefree divisors. A pair of
entries centered at `i` has product bounded by `|ρ i|`, allowing the
same absolute mass to control all errors from pairing reflected columns.
-/

@[expose] public section

namespace A36.Ramanujan

open Finset

/-- Each squarefree order contributes exactly one to the absolute mass. -/
theorem sum_abs_rho (n : ℕ) [NeZero n] :
    ∑ x : ZMod n, |ρ x| = (2 : ℝ)^n.primeFactors.card := by
  have hm (x : ZMod n) (_ : x ∈ univ) : addOrderOf x ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨order_dvd x, NeZero.ne _⟩
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ = ∑ d ∈ n.divisors, if Squarefree d then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun d hd => ?_
      have hp : (d.totient : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hd)).ne'
      rw [sum_congr rfl (g := fun _ => if Squarefree d then 1 / (d.totient : ℝ) else 0)
        (fun x hx => by rw [abs_rho, (mem_filter.mp hx).2]), sum_const,
        card_order (Nat.dvd_of_mem_divisors hd), nsmul_eq_mul]
      split <;> simp [hp]
    _ = _ := by
      rw [← sum_filter, Nat.sum_divisors_filter_squarefree (NeZero.ne n), Nat.factors_eq]
      simp [card_powerset]

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem order_two_mul (ho : Odd n) (x : ZMod n) :
    addOrderOf (2*x) = addOrderOf x := by
  simpa only [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using
    order_mul_unit (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr ho)) x

theorem rho_two_mul (ho : Odd n) (x : ZMod n) : ρ (2*x) = ρ x := by
  rw [rho_eq, rho_eq, order_two_mul ho]

private theorem totient_sqfree {m : ℕ} (h : Squarefree m) :
    m.totient = ∏ p ∈ m.primeFactors, (p-1) := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree h,
    Nat.div_self (Nat.pos_of_ne_zero h.ne_zero), one_mul]

/-- A squarefree common multiple obtained by taking each prime just once. -/
private theorem common_multiple {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    ∃ d : ℕ, a ∣ d ∧ b ∣ d ∧ Squarefree d ∧ d.totient ≤ a.totient * b.totient := by
  let d := ∏ p ∈ (a*b).primeFactors, p
  have hd : Squarefree d := Nat.squarefree_prod_primeFactors _
  have he : d.primeFactors = a.primeFactors ∪ b.primeFactors :=
    (Nat.primeFactors_prod_primeFactors _).trans (Nat.primeFactors_mul ha.ne_zero hb.ne_zero)
  refine ⟨d, ?_, ?_, hd, ?_⟩
  · rw [← Nat.prod_primeFactors_of_squarefree ha, Nat.prod_primeFactors_dvd_iff hd.ne_zero, he]
    exact subset_union_left
  · rw [← Nat.prod_primeFactors_of_squarefree hb, Nat.prod_primeFactors_dvd_iff hd.ne_zero, he]
    exact subset_union_right
  · rw [totient_sqfree ha, totient_sqfree hb, totient_sqfree hd, he, ← prod_union_inter]
    have hpos : 0 < ∏ p ∈ a.primeFactors ∩ b.primeFactors, (p-1) := by
      exact prod_pos fun _ hp => Nat.sub_pos_of_lt
        (Nat.prime_of_mem_primeFactors (mem_inter.mp hp).1).one_lt
    exact Nat.le_mul_of_pos_right _ hpos

/-- A common multiple of the orders of the two reflected arguments
kills their sum `2*i`, and hence also kills `i` for odd `n`. -/
theorem abs_rho_mul_le (ho : Odd n) (i j : ZMod n) :
    |ρ (i-j)| * |ρ (i+j)| ≤ |ρ i| := by
  rw [abs_rho (i-j), abs_rho (i+j)]
  split_ifs with h₁ h₂ h₂
  · obtain ⟨d, h₁d, h₂d, hd, ht⟩ := common_multiple h₁ h₂
    have hid : addOrderOf i ∣ d := by
      rw [← order_two_mul ho, addOrderOf_dvd_iff_nsmul_eq_zero,
        show 2*i = (i-j)+(i+j) by ring, smul_add,
        addOrderOf_dvd_iff_nsmul_eq_zero.mp h₁d, addOrderOf_dvd_iff_nsmul_eq_zero.mp h₂d, zero_add]
    have hl := Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd.ne_zero))
      (Nat.totient_dvd_of_dvd hid)
    rw [abs_rho i, ite_eq_left (hd.squarefree_of_dvd hid), one_div_mul_one_div, ← Nat.cast_mul]
    exact one_div_le_one_div_of_le
      (Nat.cast_pos.mpr (Nat.totient_pos.mpr (addOrderOf_pos _))) (Nat.cast_le.mpr (hl.trans ht))
  all_goals simp

/-- Upper bound for the sum of a pair from a common individual bound. -/
theorem rho_pair_of_le (ho : Odd n) (i j : ZMod n) {c : ℝ} (hc : 0 < c)
    (h₁ : ρ (i-j) ≤ 1/c) (h₂ : ρ (i+j) ≤ 1/c) :
    ρ (i-j) + ρ (i+j) ≤ 1/c + c * |ρ i| := by
  have h := (le_abs_self (ρ (i-j) * ρ (i+j))).trans
    ((abs_mul _ _).le.trans (abs_rho_mul_le ho i j))
  have h' := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
  have h'' := mul_nonneg hc.le h'
  have e : c * (1/c) = 1 := mul_one_div_cancel hc.ne'
  nlinarith only [h'', mul_le_mul_of_nonneg_left h hc.le,
    congrArg (fun z => z * (1/c - ρ (i-j) - ρ (i+j))) e]

theorem rho_pair (ho : Odd n) (i j : ZMod n) (h₁ : i ≠ j) (h₂ : i ≠ -j) :
    ρ (i-j) + ρ (i+j) ≤ 1/8 + 8 * |ρ i| :=
  rho_pair_of_le ho i j (by norm_num) (rho_le_eighth ho (sub_ne_zero.mpr h₁))
    (rho_le_eighth ho (fun h => h₂ (eq_neg_of_add_eq_zero_left h)))

private theorem rho_pair_all (ho : Odd n) (i j : ZMod n) :
    ρ (i-j) + ρ (i+j) ≤ 1/8 + 8 * |ρ i| +
      (if i = j then 7/8 else 0) + (if -i = j then 7/8 else 0) := by
  have ha := abs_nonneg (ρ i)
  have hl := le_abs_self (ρ i)
  by_cases h₁ : i = j
  · subst j
    rw [sub_self, rho_zero, ← two_mul, rho_two_mul ho, ite_eq_left rfl]
    split <;> linarith
  rw [ite_eq_right h₁]
  by_cases h₂ : -i = j
  · subst j
    rw [sub_neg_eq_add, ← two_mul, rho_two_mul ho, add_neg_cancel, rho_zero, ite_eq_left rfl]
    linarith
  rw [ite_eq_right h₂, add_zero, add_zero]
  exact rho_pair ho i j h₁ (mt neg_eq_iff_eq_neg.mpr h₂)

omit [NeZero n] in
private theorem diagonal_bound (B : Finset (ZMod n)) (i : ZMod n) :
    (∑ j ∈ B, if i = j then (7/8 : ℝ) else 0) ≤ 7/8 := by
  rw [sum_ite_eq]
  split <;> norm_num

/-- Row bound for a reflection-invariant layer, including the central row.
The error can be summed over disjoint layers using `sum_abs_rho`. -/
theorem rho_row (ho : Odd n) (B : Finset (ZMod n)) (he : ∀ j, -j ∈ B ↔ j ∈ B)
    (i : ZMod n) :
    ∑ j ∈ B, ρ (i-j) ≤ 7/8 + (#B : ℝ)/16 + 4*#B*|ρ i| := by
  have hneg : ∑ j ∈ B, ρ (i+j) = ∑ j ∈ B, ρ (i-j) := by
    refine sum_bij' (fun j _ => -j) (fun j _ => -j)
      (fun j hj => (he j).mpr hj) (fun j hj => (he j).mpr hj)
      (fun j _ => neg_neg j) (fun j _ => neg_neg j) ?_
    intro j _
    rw [sub_neg_eq_add]
  have h := sum_le_sum (s := B) fun j _ => rho_pair_all ho i j
  rw [sum_add_distrib, hneg, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul] at h
  linarith only [h, diagonal_bound B i, diagonal_bound B (-i)]

/-- A coarser row bound, independent of the order of the row index. -/
theorem rho_row_uniform (ho : Odd n) (B : Finset (ZMod n)) (i : ZMod n) :
    ∑ j ∈ B, ρ (i-j) ≤ 7/8 + (#B : ℝ)/8 := by
  have hh (j : ZMod n) : ρ (i-j) ≤ 1/8 + (if i = j then 7/8 else 0) := by
    split
    · subst j
      rw [sub_self, rho_zero]
      norm_num
    · rw [add_zero]
      exact rho_le_eighth ho (sub_ne_zero.mpr ‹_›)
  have h := sum_le_sum (s := B) fun j _ => hh j
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h
  linarith only [h, diagonal_bound B i]

end A36.Ramanujan
