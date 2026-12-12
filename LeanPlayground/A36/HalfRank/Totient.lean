module

public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.Data.Nat.Totient

/-!
# The totient of an odd integer with two distinct prime factors

Two different odd prime divisors contribute two distinct positive even
factors to the totient. Their product is at least eight.
-/

@[expose] public section

namespace A36.HalfRank

/-- For an odd order greater than two that is not a prime power, the
totient is a multiple of four and at least eight. -/
theorem totient_lower {n : ℕ} (hn : 2 < n) (ho : Odd n) (hm : ¬ IsPrimePow n) :
    8 ≤ n.totient ∧ 4 ∣ n.totient := by
  obtain ⟨p, hp, q, hq, hne⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le hn.le).mp hm
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hq' := Nat.prime_of_mem_primeFactors hq
  have hc := (Nat.coprime_primes hp' hq').mpr hne
  have hd := Nat.totient_dvd_of_dvd (hc.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq))
  rw [Nat.totient_mul hc, Nat.totient_prime hp', Nat.totient_prime hq'] at hd
  have even_factor {r : ℕ} (hr : r ∈ n.primeFactors) : 2 ≤ r - 1 ∧ 2 ∣ r - 1 := by
    have hr' := Nat.prime_of_mem_primeFactors hr
    have htwo : r ≠ 2 := fun h => ho.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hr)
    obtain ⟨k, hk⟩ := hr'.odd_of_ne_two htwo
    have := hr'.two_le
    omega
  obtain ⟨hp₂, hpe⟩ := even_factor hp
  obtain ⟨hq₂, hqe⟩ := even_factor hq
  refine ⟨le_trans ?_ (Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hd),
    dvd_trans (Nat.mul_dvd_mul hpe hqe) hd⟩
  by_cases h : 4 ≤ p - 1
  · exact Nat.mul_le_mul h hq₂
  · exact Nat.mul_le_mul hp₂ (show 4 ≤ q - 1 by omega)

end A36.HalfRank
