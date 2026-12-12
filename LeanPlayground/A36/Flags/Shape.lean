module

public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prime factors of odd cycle orders

Two distinct prime divisors give a strict lower bound for the totient
ratio in terms of the smaller one. Three distinct odd prime divisors
already force the order to be at least `3 * 5 * 7`.
-/

@[expose] public section

namespace A36.Flags

open Finset

/-- The ratio of the totient to the order exceeds the square of the
single-prime ratio for the smaller prime. -/
theorem two_primes {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (p-1)^2 * (q^(b+1) * (p^a*p)) < p^2 * (q^(b+1) * (p^a*p)).totient := by
  have hcop := ((Nat.coprime_primes hq hp).mpr hpq.ne').pow (b+1) (a+1)
  have h : (p-1)*q < p*(q-1) := by
    nlinarith only [hpq, Nat.sub_add_cancel hp.pos, Nat.sub_add_cancel hq.pos]
  have hpos : 0 < q^b * p^a * p * (p-1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hq.pos _) (pow_pos hp.pos _)) hp.pos)
      (Nat.sub_pos_of_lt hp.one_lt)
  rw [← pow_succ, Nat.totient_mul hcop, Nat.totient_prime_pow_succ hq,
    Nat.totient_prime_pow_succ hp, pow_succ q, pow_succ p a]
  convert Nat.mul_lt_mul_of_pos_left h hpos using 1 <;> ring

private theorem odd_factor {n p : ℕ} (ho : Odd n) (hp : p ∈ n.primeFactors) :
    p.Prime ∧ 3 ≤ p ∧ p % 2 = 1 ∧ p ∣ n := by
  obtain ⟨h, hd, _⟩ := Nat.mem_primeFactors.mp hp
  have hne : p ≠ 2 := fun he => ho.not_two_dvd_nat (he ▸ hd)
  exact ⟨h, lt_of_le_of_ne h.two_le hne.symm, h.eq_two_or_odd.resolve_left hne, hd⟩

private theorem first_two {S : Finset ℕ} (hs : 2 ≤ #S) :
    ∃ p ∈ S, ∃ q ∈ S, p < q ∧ ∀ r ∈ (S.erase p).erase q, q < r := by
  obtain ⟨p, hp, hmin⟩ := S.exists_min_image id (card_pos.mp (by omega))
  have he : (S.erase p).Nonempty := card_pos.mp (by rw [card_erase_of_mem hp]; omega)
  obtain ⟨q, hq, hmin'⟩ := (S.erase p).exists_min_image id he
  obtain ⟨hne, hq'⟩ := mem_erase.mp hq
  refine ⟨p, hp, q, hq', lt_of_le_of_ne (hmin q hq') hne.symm, fun r hr => ?_⟩
  exact lt_of_le_of_ne (hmin' r (mem_erase.mp hr).2) (mem_erase.mp hr).1.symm

/-- An odd order outside the prime powers with at most two distinct
prime factors is a product of two positive prime powers. -/
theorem shape_two {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) (hm : ¬ IsPrimePow n)
    (hc : n.primeFactors.card ≤ 2) :
    ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ n = q^(b+1) * (p^a*p) := by
  have htwo := (Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega : 2 ≤ n)).mp hm
  obtain ⟨p, hp, q, hq, hpq, _⟩ := first_two (one_lt_card_iff_nontrivial.mpr htwo)
  have heq : ({q,p} : Finset ℕ) = n.primeFactors :=
    eq_of_subset_of_card_le (insert_subset hq (singleton_subset_iff.mpr hp))
      (by rw [card_pair hpq.ne']; exact hc)
  obtain ⟨hp', _, _, hpd⟩ := odd_factor ho hp
  obtain ⟨hq', _, _, hqd⟩ := odd_factor ho hq
  have hn0 : n ≠ 0 := by omega
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (hp'.factorization_pos_of_dvd hn0 hpd).ne'
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (hq'.factorization_pos_of_dvd hn0 hqd).ne'
  refine ⟨p, q, a, b, hp', hq', hpq, ?_⟩
  have he := Nat.prod_primeFactors_pow_factorization hn0
  rwa [← heq, prod_insert (by simp [hpq.ne']), prod_singleton, ha, hb, pow_succ p] at he

/-- Three distinct odd prime factors imply an order at least `105`. -/
theorem shape_three {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) (hc : 3 ≤ n.primeFactors.card) :
    105 ≤ n := by
  obtain ⟨p, hp, q, hq, hpq, hnext⟩ := first_two (show 2 ≤ n.primeFactors.card by omega)
  have hq' : q ∈ n.primeFactors.erase p := mem_erase.mpr ⟨hpq.ne', hq⟩
  have hrem : ((n.primeFactors.erase p).erase q).Nonempty := by
    rw [← card_pos, card_erase_of_mem hq', card_erase_of_mem hp]
    omega
  obtain ⟨r, hr⟩ := hrem
  have hqr := hnext r hr
  have hr' := (mem_erase.mp (mem_erase.mp hr).2).2
  obtain ⟨hp₁, hp₂, hp₃, hpd⟩ := odd_factor ho hp
  obtain ⟨hq₁, _, hq₃, hqd⟩ := odd_factor ho hq
  obtain ⟨hr₁, _, hr₃, hrd⟩ := odd_factor ho hr'
  have hc₁ := (Nat.coprime_primes hp₁ hq₁).mpr hpq.ne
  have hc₂ := (Nat.coprime_primes hp₁ hr₁).mpr (hpq.trans hqr).ne
  have hc₃ := (Nat.coprime_primes hq₁ hr₁).mpr hqr.ne
  have hd : p * q * r ∣ n :=
    (hc₂.mul_left hc₃).mul_dvd_of_dvd_of_dvd (hc₁.mul_dvd_of_dvd_of_dvd hpd hqd) hrd
  exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul hp₂ (show 5 ≤ q by omega))
    (show 7 ≤ r by omega)) (Nat.le_of_dvd (by omega) hd)

end A36.Flags
