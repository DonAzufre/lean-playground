module

public import LeanPlayground.A36.Flags.FourShape
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin

/-!
# Odd orders with five or six distinct prime factors

The increasing list of prime divisors dominates the initial odd primes
term by term. This comparison gives lower bounds both for the order
and for the ratio of Euler's totient to the order.
-/

@[expose] public section

namespace A36.Flags

open Finset

private def lower : Fin 6 → ℕ := ![3,5,7,11,13,17]

private theorem lower_count (i : Fin 6) :
    ((range (lower i)).filter fun p => Nat.Prime p ∧ p ≠ 2).card ≤ i.val := by
  revert i
  decide +kernel

private theorem lower_le {n k : ℕ} (ho : Odd n) (f : Fin k ↪o ℕ)
    (hf : ∀ i, f i ∈ n.primeFactors) (i : Fin k) (j : Fin 6) (hij : i.val = j.val) :
    lower j ≤ f i := by
  by_contra! h
  have hs : (Iic i).map f.toEmbedding ⊆
      (range (lower j)).filter (fun p => Nat.Prime p ∧ p ≠ 2) := by
    intro p hp
    obtain ⟨l,hl,rfl⟩ := mem_map.mp hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp (hf l)
    refine mem_filter.mpr ⟨mem_range.mpr ((f.monotone (mem_Iic.mp hl)).trans_lt h), hp, ?_⟩
    exact fun he => ho.not_two_dvd_nat (he ▸ hd)
  have hcard := (card_le_card hs).trans (lower_count j)
  rw [card_map, Fin.card_Iic, hij] at hcard
  omega

private theorem ratio_lower {n k : ℕ} (hc : n.primeFactors.card = k) (g : Fin k → ℕ)
    (hg : ∀ i, g i ≤ n.primeFactors.orderEmbOfFin hc i) :
    (∏ i, (g i - 1)) * n ≤ (∏ i, g i) * n.totient := by
  let f := n.primeFactors.orderEmbOfFin hc
  have h (i : Fin k) : (g i - 1) * f i ≤ g i * (f i - 1) := by
    rw [Nat.sub_mul, Nat.mul_sub, one_mul, mul_one]
    exact Nat.sub_le_sub_left (hg i) _
  have hp := prod_le_prod (s := univ) (fun i _ => h i)
  rw [prod_mul_distrib, prod_mul_distrib] at hp
  have hpos : 0 < ∏ p ∈ n.primeFactors, p := prod_pos fun p hp =>
    (Nat.mem_primeFactors.mp hp).1.pos
  apply Nat.le_of_mul_le_mul_right _ hpos
  rw [mul_assoc, mul_assoc, Nat.totient_mul_prod_primeFactors, ← map_orderEmbOfFin_univ _ hc,
    prod_map, prod_map, mul_left_comm _ n, mul_left_comm (∏ i, g i) n]
  exact Nat.mul_le_mul_left _ hp

/-- With exactly five distinct odd prime factors, the totient ratio is
at least `5760/15015`, hence at least `143/375`. -/
theorem five_ratio {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) (hc : n.primeFactors.card = 5) :
    143*n ≤ 375*n.totient := by
  have hpos := (show 0 < 5 by decide).trans_le hn
  have h := ratio_lower hc (fun i => lower i.castSucc) fun i =>
    lower_le ho _ (orderEmbOfFin_mem _ hc) i i.castSucc rfl
  rw [show (∏ i : Fin 5, (lower i.castSucc - 1)) = 5760 by decide +kernel,
    show (∏ i : Fin 5, lower i.castSucc) = 15015 by decide +kernel] at h
  omega

/-- The first six odd primes have product `255255`. -/
theorem shape_six {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) (hc : 6 ≤ n.primeFactors.card) :
    255255 ≤ n := by
  let f := (Fin.castLEOrderEmb hc).trans (n.primeFactors.orderEmbOfFin rfl)
  have hf (i) : f i ∈ n.primeFactors := orderEmbOfFin_mem _ rfl (Fin.castLE hc i)
  have hsub : univ.map f.toEmbedding ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_map.mp hp
    exact hf i
  have hd := (prod_dvd_prod_of_subset _ _ (fun p => p) hsub).trans (Nat.prod_primeFactors_dvd n)
  rw [prod_map] at hd
  rw [← show (∏ i, lower i) = 255255 by decide +kernel]
  exact (prod_le_prod fun i _ => lower_le ho f hf i i rfl).trans (Nat.le_of_dvd (by omega) hd)

/-- Adjoining the missing factor three reduces the five-prime bound to
the six-prime bound. -/
theorem shape_five_not_three {n : ℕ} (hn : 5 ≤ n) (ho : Odd n)
    (hc : 5 ≤ n.primeFactors.card) (h : ¬3 ∣ n) : 85085 ≤ n := by
  have h3 : 3 ∉ n.primeFactors := fun hm => h (Nat.dvd_of_mem_primeFactors hm)
  have hcard : 6 ≤ (3*n).primeFactors.card := by
    rw [Nat.primeFactors_mul (by decide) (by omega), Nat.prime_three.primeFactors,
      singleton_union, card_insert_of_notMem h3]
    omega
  have := shape_six (by omega) ((by decide : Odd 3).mul ho) hcard
  omega

end A36.Flags
