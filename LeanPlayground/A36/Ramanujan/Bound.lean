module

public import LeanPlayground.A36.Ramanujan.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Positivity

/-!
# Pointwise bounds for Ramanujan sums of odd order

A positive Möbius value away from order one requires at least two
different odd primes. The two smallest eligible primes bound the totient
from below. Additional order restrictions give stronger bounds.
-/

@[expose] public section

namespace A36.Ramanujan

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable {n : ℕ} [NeZero n] {x : ZMod n}

theorem abs_rho (x : ZMod n) :
    |ρ x| = if Squarefree (addOrderOf x) then 1 / ((addOrderOf x).totient : ℝ) else 0 := by
  rw [rho_eq, abs_div, ← Int.cast_abs, abs_moebius, abs_of_nonneg (Nat.cast_nonneg _)]
  split <;> simp

theorem abs_rho_le_inv (x : ZMod n) :
    |ρ x| ≤ 1 / ((addOrderOf x).totient : ℝ) := by
  rw [abs_rho]
  split
  · exact le_rfl
  · positivity

theorem abs_rho_le_one (x : ZMod n) : |ρ x| ≤ 1 := by
  have ht := Nat.totient_pos.mpr (addOrderOf_pos x)
  exact (abs_rho_le_inv x).trans (one_div_le_one_div_of_le zero_lt_one
    (show (1 : ℝ) ≤ (addOrderOf x).totient by exact_mod_cast ht) |>.trans_eq (div_one _))

theorem rho_le_one (x : ZMod n) : ρ x ≤ 1 := (le_abs_self _).trans (abs_rho_le_one x)

theorem rho_pos_moebius (hx : 0 < ρ x) : μ (addOrderOf x) = 1 := by
  have hn := Nat.totient_pos.mpr (addOrderOf_pos x)
  have hp : (0 : ℝ) < (addOrderOf x).totient := by exact_mod_cast hn
  rw [rho_eq, lt_div_iff₀ hp, zero_mul, Int.cast_pos] at hx
  have := moebius_eq_or (addOrderOf x)
  omega

/-- A nontrivial order with positive Möbius value contains a second
distinct prime, whichever prime divisor was selected first. -/
private theorem second_prime {d p : ℕ} (hd : μ d = 1) (hp : p.Prime) (hpd : p ∣ d) :
    ∃ q : ℕ, q.Prime ∧ p ≠ q ∧ p*q ∣ d ∧ (p-1)*(q-1) ≤ d.totient := by
  have hs := moebius_ne_zero_iff_squarefree.mp (by rw [hd]; decide : μ d ≠ 0)
  obtain ⟨r, rfl⟩ := hpd
  have hr : r ≠ 1 := by
    rintro rfl
    rw [mul_one, moebius_apply_prime hp] at hd
    contradiction
  obtain ⟨q, hq, hqr⟩ := Nat.exists_prime_and_dvd hr
  have hdiv := Nat.mul_dvd_mul_left p hqr
  have hne : p ≠ q := by
    rintro rfl
    exact Nat.squarefree_iff_prime_squarefree.mp hs p hp hdiv
  refine ⟨q, hq, hne, hdiv, ?_⟩
  have h := Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hs.ne_zero))
    (Nat.totient_dvd_of_dvd hdiv)
  rwa [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hne), Nat.totient_prime hp,
    Nat.totient_prime hq] at h

omit [NeZero n] in
private theorem order_ne_one (hx : x ≠ 0) : addOrderOf x ≠ 1 := by
  intro h
  exact hx (by simpa only [h, one_smul] using addOrderOf_nsmul_eq_zero x)

private theorem two_primes (ho : Odd n) (hx : x ≠ 0) (hr : 0 < ρ x) :
    ∃ p q : ℕ, 3 ≤ p ∧ p+2 ≤ q ∧ p ∣ addOrderOf x ∧
      (p-1)*(q-1) ≤ (addOrderOf x).totient := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (order_ne_one hx)
  obtain ⟨q, hq, hne, hd, ht⟩ := second_prime (rho_pos_moebius hr) hp hpd
  have hqd := (dvd_mul_left q p).trans hd
  have h₁ := Nat.odd_iff.mp (ho.of_dvd_nat (hpd.trans (order_dvd x)))
  have h₂ := Nat.odd_iff.mp (ho.of_dvd_nat (hqd.trans (order_dvd x)))
  have := hp.two_le
  have := hq.two_le
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨p, q, by omega, by omega, hpd, ht⟩
  · exact ⟨q, p, by omega, by omega, hqd, (Nat.mul_comm _ _).trans_le ht⟩

private theorem rho_le_of_totient (x : ZMod n) {a : ℕ} (ha : 0 < a)
    (h : 0 < ρ x → a ≤ (addOrderOf x).totient) : ρ x ≤ 1 / (a : ℝ) := by
  rcases le_or_gt (ρ x) 0 with hr | hr
  · exact hr.trans (by positivity)
  exact (le_abs_self _).trans ((abs_rho_le_inv _).trans
    (one_div_le_one_div_of_le (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr (h hr))))

/-- The bound is attained at order 15. -/
theorem rho_le_eighth (ho : Odd n) (hx : x ≠ 0) : ρ x ≤ 1 / 8 := by
  suffices h : ρ x ≤ 1 / ((8 : ℕ) : ℝ) by simpa using h
  refine rho_le_of_totient _ (by decide) fun hr => ?_
  obtain ⟨p, q, hp, hq, _, ht⟩ := two_primes ho hx hr
  exact (Nat.mul_le_mul (show 2 ≤ p-1 by omega) (show 4 ≤ q-1 by omega)).trans ht

/-- Excluding orders divisible by three moves the first possible
positive value to order 35. -/
theorem rho_le_twenty_fourth (ho : Odd n) (hx : x ≠ 0) (h3 : ¬3 ∣ addOrderOf x) :
    ρ x ≤ 1 / 24 := by
  suffices h : ρ x ≤ 1 / ((24 : ℕ) : ℝ) by simpa using h
  refine rho_le_of_totient _ (by decide) fun hr => ?_
  obtain ⟨p, q, hp, hq, hpd, ht⟩ := two_primes ho hx hr
  have hne : p ≠ 3 := fun e => h3 (e ▸ hpd)
  have := Nat.odd_iff.mp (ho.of_dvd_nat (hpd.trans (order_dvd x)))
  exact (Nat.mul_le_mul (show 4 ≤ p-1 by omega) (show 6 ≤ q-1 by omega)).trans ht

/-- Outside the subgroup killed by 105, a squarefree order needs a prime
factor at least 11. The bound is attained at order 33. -/
theorem rho_le_twentieth (ho : Odd n) (h105 : ¬addOrderOf x ∣ 105) : ρ x ≤ 1 / 20 := by
  suffices h : ρ x ≤ 1 / ((20 : ℕ) : ℝ) by simpa using h
  refine rho_le_of_totient _ (by decide) fun hr => ?_
  have hm := rho_pos_moebius hr
  have hs := moebius_ne_zero_iff_squarefree.mp (by rw [hm]; decide : μ (addOrderOf x) ≠ 0)
  have hsub : ¬(addOrderOf x).primeFactors ⊆ (105 : ℕ).primeFactors := by
    rw [← Nat.prod_primeFactors_dvd_iff (by decide : 105 ≠ 0),
      Nat.prod_primeFactors_of_squarefree hs]
    exact h105
  obtain ⟨p, hp, hnot⟩ := Finset.not_subset.mp hsub
  obtain ⟨hp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
  have hpo := Nat.odd_iff.mp (ho.of_dvd_nat (hpd.trans (order_dvd x)))
  have hlarge : 11 ≤ p := by
    by_contra! h
    exact hnot ((by decide +kernel : ∀ i : Fin 11, i.val.Prime → i.val % 2 = 1 →
      i.val ∈ (105 : ℕ).primeFactors) ⟨p, h⟩ hp hpo)
  obtain ⟨q, hq, _, hd, ht⟩ := second_prime hm hp hpd
  have := Nat.odd_iff.mp (ho.of_dvd_nat ((dvd_mul_left q p).trans (hd.trans (order_dvd x))))
  have := hq.two_le
  exact (Nat.mul_le_mul (show 10 ≤ p-1 by omega) (show 2 ≤ q-1 by omega)).trans ht

end A36.Ramanujan
