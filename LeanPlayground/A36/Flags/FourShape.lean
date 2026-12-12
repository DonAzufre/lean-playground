module

public import LeanPlayground.A36.Flags.ThreeShape
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

/-!
# Four and five distinct prime divisors

Sorting the prime divisors of an odd order gives a lower bound for every
successive factor. The first four also bound the totient ratio when the
order has exactly four distinct prime divisors.
-/

@[expose] public section

namespace A36.Flags

open Finset

private theorem first_four {S : Finset ℕ} (hs : 4 ≤ #S) :
    ∃ p ∈ S, ∃ q ∈ S, ∃ l ∈ S, ∃ r ∈ S, p < q ∧ q < l ∧ l < r ∧
      (5 ≤ #S → ∃ s ∈ S, r < s) := by
  let f := S.orderEmbOfFin rfl
  refine ⟨f ⟨0, by omega⟩, orderEmbOfFin_mem .., f ⟨1, by omega⟩, orderEmbOfFin_mem ..,
    f ⟨2, by omega⟩, orderEmbOfFin_mem .., f ⟨3, by omega⟩, orderEmbOfFin_mem ..,
    f.strictMono (by exact Nat.lt_succ_self _), f.strictMono (by exact Nat.lt_succ_self _),
    f.strictMono (by exact Nat.lt_succ_self _), fun h => ?_⟩
  exact ⟨f ⟨4, by omega⟩, orderEmbOfFin_mem .., f.strictMono (by exact Nat.lt_succ_self _)⟩

private theorem data_odd {n p : ℕ} (ho : Odd n) (hp : p ∈ n.primeFactors) :
    p.Prime ∧ 3 ≤ p ∧ p % 2 = 1 ∧ p ≠ 9 ∧ ∃ a : ℕ, n.factorization p = a+1 := by
  obtain ⟨h, hd, hn⟩ := Nat.mem_primeFactors.mp hp
  have hne : p ≠ 2 := fun he => ho.not_two_dvd_nat (he ▸ hd)
  exact ⟨h, lt_of_le_of_ne h.two_le hne.symm, h.eq_two_or_odd.resolve_left hne,
    fun he => (by decide : ¬ Nat.Prime 9) (he ▸ h),
    Nat.exists_eq_succ_of_ne_zero (h.factorization_pos_of_dvd hn hd).ne'⟩

private theorem four_dvd {n p q l r : ℕ} (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (hl : l ∈ n.primeFactors) (hr : r ∈ n.primeFactors) (hpq : p < q) (hql : q < l)
    (hlr : l < r) :
    (∏ x ∈ ({p,q,l,r} : Finset ℕ), x) = p*q*l*r ∧ p*q*l*r ∣ n := by
  have hsub : ({p,q,l,r} : Finset ℕ) ⊆ n.primeFactors :=
    insert_subset hp (insert_subset hq (insert_subset hl (singleton_subset_iff.mpr hr)))
  have hd := (prod_dvd_prod_of_subset _ _ (fun x => x) hsub).trans (Nat.prod_primeFactors_dvd n)
  have he : (∏ x ∈ ({p,q,l,r} : Finset ℕ), x) = p*q*l*r := by
    rw [prod_insert (by simp [hpq.ne, (hpq.trans hql).ne, ((hpq.trans hql).trans hlr).ne]),
      prod_insert (by simp [hql.ne, (hql.trans hlr).ne]), prod_insert (by simp [hlr.ne]),
      prod_singleton, ← mul_assoc, ← mul_assoc]
  exact ⟨he, he ▸ hd⟩

private theorem quad_data {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) (hc : n.primeFactors.card = 4) :
    ∃ p q l r a b c d : ℕ, p.Prime ∧ q.Prime ∧ l.Prime ∧ r.Prime ∧
      p < q ∧ q < l ∧ l < r ∧ n = (p^a*p)*(q^b*q)*(l^c*l)*(r^d*r) ∧
      3 ≤ p ∧ 5 ≤ q ∧ 7 ≤ l ∧ 11 ≤ r := by
  obtain ⟨p,hp,q,hq,l,hl,r,hr,hpq,hql,hlr,_⟩ := first_four hc.ge
  obtain ⟨hp',hp₂,hp₃,_,a,ha⟩ := data_odd ho hp
  obtain ⟨hq',_,hq₃,_,b,hb⟩ := data_odd ho hq
  obtain ⟨hl',_,hl₃,_,c,he⟩ := data_odd ho hl
  obtain ⟨hr',_,hr₃,hr₉,d,hd⟩ := data_odd ho hr
  have hp₀ : p ∉ ({q,l,r} : Finset ℕ) := by
    simp [hpq.ne, (hpq.trans hql).ne, ((hpq.trans hql).trans hlr).ne]
  have hq₀ : q ∉ ({l,r} : Finset ℕ) := by simp [hql.ne, (hql.trans hlr).ne]
  have heq : ({p,q,l,r} : Finset ℕ) = n.primeFactors :=
    eq_of_subset_of_card_le
      (insert_subset hp (insert_subset hq (insert_subset hl (singleton_subset_iff.mpr hr))))
      (by rw [card_insert_of_notMem hp₀, card_insert_of_notMem hq₀, card_pair hlr.ne, hc])
  refine ⟨p,q,l,r,a,b,c,d,hp',hq',hl',hr',hpq,hql,hlr,?_,hp₂,by omega,by omega,by omega⟩
  have h := Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)
  rw [← heq, prod_insert hp₀, prod_insert hq₀, prod_insert (by simp [hlr.ne]), prod_singleton,
    ha, hb, he, hd, pow_succ p, pow_succ q, pow_succ l, pow_succ r] at h
  simpa only [mul_assoc] using h

/-- Factor an odd order with exactly four distinct primes into increasing
prime powers with strictly positive exponents. -/
theorem shape_quad {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) (hc : n.primeFactors.card = 4) :
    ∃ p q l r a b c d : ℕ, p.Prime ∧ q.Prime ∧ l.Prime ∧ r.Prime ∧
      p < q ∧ q < l ∧ l < r ∧ n = (p^a*p)*(q^b*q)*(l^c*l)*(r^d*r) := by
  obtain ⟨p,q,l,r,a,b,c,d,hp,hq,hl,hr,hpq,hql,hlr,he,_⟩ := quad_data hn ho hc
  exact ⟨p,q,l,r,a,b,c,d,hp,hq,hl,hr,hpq,hql,hlr,he⟩

/-- Euler's totient on a product of powers of four increasing primes. -/
theorem totient_quad {p q l r a b c d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hl : l.Prime) (hr : r.Prime) (hpq : p < q) (hql : q < l) (hlr : l < r) :
    ((p^a*p)*(q^b*q)*(l^c*l)*(r^d*r)).totient =
      (p^a*(p-1))*(q^b*(q-1))*(l^c*(l-1))*(r^d*(r-1)) := by
  have cop {x e : ℕ} (hx : x.Prime) (hxr : x < r) :
      (x^e*x).Coprime (r^d*r) := by
    rw [← pow_succ, ← pow_succ]
    exact ((Nat.coprime_primes hx hr).mpr hxr.ne).pow _ _
  rw [Nat.totient_mul (((cop hp ((hpq.trans hql).trans hlr)).mul_left
    (cop hq (hql.trans hlr))).mul_left (cop hl hlr)), totient_triple hp hq hl hpq hql,
    ← pow_succ r d, Nat.totient_prime_pow_succ hr]

/-- Four odd prime factors give a totient ratio at least `31/75`. -/
theorem four_ratio {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) (hc : n.primeFactors.card = 4) :
    31*n ≤ 75*n.totient := by
  obtain ⟨p,q,l,r,a,b,c,d,hp,hq,hl,hr,hpq,hql,hlr,he,h₁,h₂,h₃,h₄⟩ := quad_data hn ho hc
  have hscale {x t : ℕ} (e : ℕ) (hx : t+1 ≤ x) :
      t * (x^e*x) ≤ (t+1) * (x^e*(x-1)) := by
    have h : t*x ≤ (t+1)*(x-1) := by
      rw [Nat.mul_sub, mul_one, add_mul, one_mul]
      omega
    rw [mul_left_comm t, mul_left_comm (t+1)]
    exact Nat.mul_le_mul_left _ h
  have bound : 480*n ≤ 1155*n.totient := by
    rw [he, totient_quad hp hq hl hr hpq hql hlr]
    convert Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (hscale a (t := 2) h₁) (hscale b (t := 4) h₂))
      (hscale c (t := 6) h₃)) (hscale d (t := 10) h₄) using 1 <;> ring
  omega

/-- Five distinct odd prime divisors force order at least `15015`. -/
theorem shape_five {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) (hc : 5 ≤ n.primeFactors.card) :
    15015 ≤ n := by
  obtain ⟨p,hp,q,hq,l,hl,r,hr,hpq,hql,hlr,hnext⟩ := first_four (show 4 ≤ n.primeFactors.card by omega)
  obtain ⟨s,hs,hrs⟩ := hnext hc
  obtain ⟨_,hp₂,hp₃,_,_⟩ := data_odd ho hp
  obtain ⟨_,_,hq₃,_,_⟩ := data_odd ho hq
  obtain ⟨_,_,hl₃,_,_⟩ := data_odd ho hl
  obtain ⟨_,_,hr₃,hr₉,_⟩ := data_odd ho hr
  obtain ⟨_,_,hs₃,_,_⟩ := data_odd ho hs
  have hs₀ : s ∉ ({p,q,l,r} : Finset ℕ) := by
    simp [hrs.ne', (hlr.trans hrs).ne', (hql.trans (hlr.trans hrs)).ne',
      (hpq.trans (hql.trans (hlr.trans hrs))).ne']
  have hsub : ({s,p,q,l,r} : Finset ℕ) ⊆ n.primeFactors :=
    insert_subset hs (insert_subset hp
      (insert_subset hq (insert_subset hl (singleton_subset_iff.mpr hr))))
  have hd := (prod_dvd_prod_of_subset _ _ (fun x => x) hsub).trans (Nat.prod_primeFactors_dvd n)
  rw [prod_insert hs₀, (four_dvd hp hq hl hr hpq hql hlr).1, mul_comm] at hd
  exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul hp₂ (show 5 ≤ q by omega)) (show 7 ≤ l by omega))
    (show 11 ≤ r by omega)) (show 13 ≤ s by omega)) (Nat.le_of_dvd (by omega) hd)

/-- Without the prime three, four distinct odd prime factors already
give order at least `5 * 7 * 11 * 13`. -/
theorem shape_four_not_three {n : ℕ} (hn : 5 ≤ n) (ho : Odd n)
    (hc : 4 ≤ n.primeFactors.card) (h : ¬3 ∣ n) : 5005 ≤ n := by
  obtain ⟨p,hp,q,hq,l,hl,r,hr,hpq,hql,hlr,_⟩ := first_four hc
  obtain ⟨_,hp₂,hp₃,_,_⟩ := data_odd ho hp
  obtain ⟨_,_,hq₃,_,_⟩ := data_odd ho hq
  obtain ⟨_,_,hl₃,hl₉,_⟩ := data_odd ho hl
  obtain ⟨_,_,hr₃,_,_⟩ := data_odd ho hr
  have hne : p ≠ 3 := fun he => h (he ▸ Nat.dvd_of_mem_primeFactors hp)
  have hd := (four_dvd hp hq hl hr hpq hql hlr).2
  exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (show 5 ≤ p by omega) (show 7 ≤ q by omega)) (show 11 ≤ l by omega))
    (show 13 ≤ r by omega)) (Nat.le_of_dvd (by omega) hd)

end A36.Flags
