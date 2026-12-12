module

public import LeanPlayground.A36.Flags.Shape

/-!
# Orders with at least three distinct odd prime factors

We separate the product of exactly three prime powers and compute its
totient. The next possible case has order at least `3 * 5 * 7 * 11`.
-/

@[expose] public section

namespace A36.Flags

open Finset

private theorem take_min {S : Finset ℕ} (hs : 0 < #S) :
    ∃ p ∈ S, ∀ q ∈ S.erase p, p < q := by
  obtain ⟨p, hp, hmin⟩ := S.exists_min_image id (card_pos.mp hs)
  exact ⟨p, hp, fun q hq =>
    lt_of_le_of_ne (hmin q (mem_erase.mp hq).2) (mem_erase.mp hq).1.symm⟩

private theorem first_three {S : Finset ℕ} (hs : 3 ≤ #S) :
    ∃ p ∈ S, ∃ q ∈ S, ∃ l ∈ S, p < q ∧ q < l ∧
      ∀ r ∈ ((S.erase p).erase q).erase l, l < r := by
  obtain ⟨p, hp, hmin⟩ := take_min (show 0 < #S by omega)
  obtain ⟨q, hq, hmin'⟩ := take_min (show 0 < #(S.erase p) by rw [card_erase_of_mem hp]; omega)
  obtain ⟨l, hl, hmin''⟩ := take_min (show 0 < #((S.erase p).erase q) by
    rw [card_erase_of_mem hq, card_erase_of_mem hp]
    omega)
  exact ⟨p, hp, q, (mem_erase.mp hq).2, l, (mem_erase.mp (mem_erase.mp hl).2).2,
    hmin q hq, hmin' l hl, hmin''⟩

private theorem factor_data {n p : ℕ} (ho : Odd n) (hp : p ∈ n.primeFactors) :
    p.Prime ∧ 3 ≤ p ∧ p % 2 = 1 ∧ p ∣ n ∧ ∃ a : ℕ, n.factorization p = a+1 := by
  obtain ⟨h, hd, hn⟩ := Nat.mem_primeFactors.mp hp
  have hne : p ≠ 2 := fun he => ho.not_two_dvd_nat (he ▸ hd)
  exact ⟨h, lt_of_le_of_ne h.two_le hne.symm, h.eq_two_or_odd.resolve_left hne, hd,
    Nat.exists_eq_succ_of_ne_zero (h.factorization_pos_of_dvd hn hd).ne'⟩

/-- An odd order with exactly three distinct prime factors is the
product of positive powers of three increasing primes. -/
theorem shape_triple {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) (hc : n.primeFactors.card = 3) :
    ∃ p q l a b c : ℕ, p.Prime ∧ q.Prime ∧ l.Prime ∧ p < q ∧ q < l ∧
      n = (p^a*p) * (q^b*q) * (l^c*l) := by
  obtain ⟨p, hp, q, hq, l, hl, hpq, hql, _⟩ := first_three hc.ge
  obtain ⟨hp', _, _, _, a, ha⟩ := factor_data ho hp
  obtain ⟨hq', _, _, _, b, hb⟩ := factor_data ho hq
  obtain ⟨hl', _, _, _, c, hc'⟩ := factor_data ho hl
  have hnot : p ∉ ({q,l} : Finset ℕ) := by simp [hpq.ne, (hpq.trans hql).ne]
  have heq : ({p,q,l} : Finset ℕ) = n.primeFactors :=
    eq_of_subset_of_card_le (insert_subset hp (insert_subset hq (singleton_subset_iff.mpr hl)))
      (by rw [card_insert_of_notMem hnot, card_pair hql.ne, hc])
  refine ⟨p, q, l, a, b, c, hp', hq', hl', hpq, hql, ?_⟩
  have he := Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)
  rwa [← heq, prod_insert hnot, prod_insert (by simp [hql.ne]), prod_singleton,
    ha, hb, hc', pow_succ p, pow_succ q, pow_succ l, ← mul_assoc] at he

/-- Euler's totient for a product of powers of three increasing primes. -/
theorem totient_triple {p q l a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hl : l.Prime) (hpq : p < q) (hql : q < l) :
    ((p^a*p) * (q^b*q) * (l^c*l)).totient =
      (p^a*(p-1)) * (q^b*(q-1)) * (l^c*(l-1)) := by
  have hc₁ := ((Nat.coprime_primes hp hq).mpr hpq.ne).pow (a+1) (b+1)
  have hc₂ := ((Nat.coprime_primes hp hl).mpr (hpq.trans hql).ne).pow (a+1) (c+1)
  have hc₃ := ((Nat.coprime_primes hq hl).mpr hql.ne).pow (b+1) (c+1)
  rw [← pow_succ p, ← pow_succ q, ← pow_succ l, Nat.totient_mul (hc₂.mul_left hc₃),
    Nat.totient_mul hc₁, Nat.totient_prime_pow_succ hp, Nat.totient_prime_pow_succ hq,
    Nat.totient_prime_pow_succ hl]

/-- Four distinct odd prime factors force the order to be at least `1155`. -/
theorem shape_four {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) (hc : 4 ≤ n.primeFactors.card) :
    1155 ≤ n := by
  obtain ⟨p, hp, q, hq, l, hl, hpq, hql, hnext⟩ :=
    first_three (show 3 ≤ n.primeFactors.card by omega)
  have hq' : q ∈ n.primeFactors.erase p := mem_erase.mpr ⟨hpq.ne', hq⟩
  have hl' : l ∈ (n.primeFactors.erase p).erase q :=
    mem_erase.mpr ⟨hql.ne', mem_erase.mpr ⟨(hpq.trans hql).ne', hl⟩⟩
  have hrem : (((n.primeFactors.erase p).erase q).erase l).Nonempty := by
    rw [← card_pos, card_erase_of_mem hl', card_erase_of_mem hq', card_erase_of_mem hp]
    omega
  obtain ⟨r, hr⟩ := hrem
  have hlr := hnext r hr
  have hr' := (mem_erase.mp (mem_erase.mp (mem_erase.mp hr).2).2).2
  obtain ⟨hp₁, hp₂, hp₃, hpd, _⟩ := factor_data ho hp
  obtain ⟨hq₁, _, hq₃, hqd, _⟩ := factor_data ho hq
  obtain ⟨hl₁, _, hl₃, hld, _⟩ := factor_data ho hl
  obtain ⟨hr₁, _, hr₃, hrd, _⟩ := factor_data ho hr'
  have hne : r ≠ 9 := fun he => (by decide : ¬ Nat.Prime 9) (he ▸ hr₁)
  have hc₁ := (Nat.coprime_primes hp₁ hq₁).mpr hpq.ne
  have hc₂ := (Nat.coprime_primes hp₁ hl₁).mpr (hpq.trans hql).ne
  have hc₃ := (Nat.coprime_primes hq₁ hl₁).mpr hql.ne
  have hc₄ := (Nat.coprime_primes hp₁ hr₁).mpr ((hpq.trans hql).trans hlr).ne
  have hc₅ := (Nat.coprime_primes hq₁ hr₁).mpr (hql.trans hlr).ne
  have hc₆ := (Nat.coprime_primes hl₁ hr₁).mpr hlr.ne
  have hd : p * q * l * r ∣ n :=
    ((hc₄.mul_left hc₅).mul_left hc₆).mul_dvd_of_dvd_of_dvd
      ((hc₂.mul_left hc₃).mul_dvd_of_dvd_of_dvd (hc₁.mul_dvd_of_dvd_of_dvd hpd hqd) hld) hrd
  exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp₂ (show 5 ≤ q by omega))
    (show 7 ≤ l by omega)) (show 11 ≤ r by omega)) (Nat.le_of_dvd (by omega) hd)

end A36.Flags
