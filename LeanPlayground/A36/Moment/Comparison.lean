module

public import LeanPlayground.A36.Mirror.Factor
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Product comparison for odd prime divisors

Use consecutive odd primes for the first `k` divisors. Each additional
prime contributes at least two to the order, at least one to the
totient, and at most one to the reflection product.
-/

@[expose] public section

namespace A36.Moment.Model

open Finset

/-- The longest comparison starts at 17 and requires twelve primes. -/
def ref (j : ℕ) : ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61].getD j 61

/-- Integer upper bound on 1000 times the local factor. -/
def score (p : ℕ) : ℕ :=
  if p ≤ 7 then 1000 else if p ≤ 11 then 700 else if p ≤ 13 then 628 else 560

/-- Integer products for the reference prime interval. -/
def block (f : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => block f i k * f (ref (i+k))

abbrev order (i k : ℕ) := block id i k
abbrev phi (i k : ℕ) := block (fun p => p-1) i k
abbrev weight (i k : ℕ) := block score i k

private theorem score_anti : Antitone score := by
  intro p q hpq
  unfold score
  split_ifs <;> omega

private theorem score_eq (p : ℕ) (hp : p.Prime) : Mirror.factor p * 1000 = score p := by
  have gap : p ≤ 7 ∨ p = 11 ∨ p = 13 ∨ 13 < p := by
    have h : ∀ q : Fin 14, q.val.Prime → q.val ≤ 7 ∨ q.val = 11 ∨ q.val = 13 := by
      decide +kernel
    by_cases h' : p < 14
    · have h'' : p ≤ 7 ∨ p = 11 ∨ p = 13 := h ⟨p,h'⟩ hp
      tauto
    · omega
  rcases gap with hp | rfl | rfl | hp
  · norm_num [Mirror.factor, score, hp]
  · norm_num [Mirror.factor, score]
  · norm_num [Mirror.factor, score]
  · unfold Mirror.factor score
    split_ifs <;> first | omega | norm_num

private theorem next (j p : ℕ) (hj : j < 16) (hp : p.Prime) (h : ref j < p) :
    ref (j+1) ≤ p := by
  have h₁ : ∀ i : Fin 16, ref (i.val+1) ≤ 61 := by decide +kernel
  have h₂ : ∀ i : Fin 16, ∀ q : Fin 61,
      ref i.val < q.val → q.val < ref (i.val+1) → ¬ q.val.Prime := by decide +kernel
  by_contra! hlt
  exact h₂ ⟨j,hj⟩ ⟨p,hlt.trans_le (h₁ ⟨j,hj⟩)⟩ h hlt hp

private def padded (i k j : ℕ) := if j < k then ref (i+j) else 2

private theorem padded_prod (f : ℕ → ℕ) (i : ℕ) {k m : ℕ} (hm : k ≤ m) :
    ∏ j : Fin m, f (padded i k j.val) = block f i k * f 2 ^ (m-k) := by
  have blk (l : ℕ) : (∏ j ∈ range l, f (ref (i+j))) = block f i l := by
    induction l with
    | zero => simp [block]
    | succ l ih => rw [prod_range_succ, ih, block]
  rw [Fin.prod_univ_eq_prod_range (fun j => f (padded i k j))]
  conv_lhs => arg 1; rw [← Nat.add_sub_of_le hm]
  rw [prod_range_add, ← blk]
  congr 1
  · exact prod_congr rfl fun j hj => by simp [padded, mem_range.mp hj]
  · simp [padded, Nat.not_lt.mpr (Nat.le_add_right _ _)]

variable {n i k : ℕ}

private theorem padded_le (hmin : ref i ≤ n.minFac) (hi : i+k ≤ 17) :
    ∀ j : Fin n.primeFactors.card,
      padded i k j.val ≤ n.primeFactors.orderEmbOfFin rfl j := by
  let f := n.primeFactors.orderEmbOfFin rfl
  have hf (j) : f j ∈ n.primeFactors := orderEmbOfFin_mem _ rfl j
  have hp (j) := Nat.prime_of_mem_primeFactors (hf j)
  rintro ⟨j,hj⟩
  change padded i k j ≤ f ⟨j,hj⟩
  induction j with
  | zero =>
    have h := hmin.trans (Nat.minFac_le_of_dvd (hp ⟨0,hj⟩).two_le
      (Nat.dvd_of_mem_primeFactors (hf ⟨0,hj⟩)))
    simp only [padded, add_zero]
    split
    · exact h
    · exact (hp ⟨0,hj⟩).two_le
  | succ j ih =>
    have hj' : j < n.primeFactors.card := by omega
    specialize ih hj'
    unfold padded at ih ⊢
    split
    · rename_i hkj
      rw [ite_eq_left (show j < k by omega)] at ih
      rw [← add_assoc]
      exact next _ _ (by omega) (hp ⟨j+1,hj⟩)
        (ih.trans_lt (f.strictMono (show (⟨j,hj'⟩ : Fin _) < ⟨j+1,hj⟩ from Nat.lt_succ_self _)))
    · exact (hp _).two_le

/-- Joint Euler product and local reflection factor comparison.
The last inequality is sharp when all prime divisors have been listed. -/
theorem compare (hn : 0 < n) (hmin : ref i ≤ n.minFac)
    (hi : i+k ≤ 17) (hk : k ≤ n.primeFactors.card) :
    order i k * 2^(n.primeFactors.card-k) ≤ n ∧
    phi i k ≤ n.totient ∧
    (∏ p ∈ n.primeFactors, Mirror.factor p) * (1000:ℝ)^k ≤ weight i k ∧
    phi i k * n ≤ order i k * 2^(n.primeFactors.card-k) * n.totient := by
  let f := n.primeFactors.orderEmbOfFin rfl
  let g (j : Fin n.primeFactors.card) := padded i k j.val
  have hf (j) : f j ∈ n.primeFactors := orderEmbOfFin_mem _ rfl j
  have hg (j) : g j ≤ f j := padded_le hmin hi j
  have trans (w : ℕ → ℕ) : (∏ p ∈ n.primeFactors, w p) = ∏ j, w (f j) := by
    conv_lhs => rw [← map_orderEmbOfFin_univ n.primeFactors rfl, prod_map]
    rfl
  have hbase : (∏ j, g j) = order i k * 2^(n.primeFactors.card-k) := padded_prod id i hk
  have hphi : (∏ j, (g j-1)) = phi i k := by
    simpa only [show 2-1=1 by decide, one_pow, mul_one] using padded_prod (fun p => p-1) i hk
  have hpos : 0 < ∏ j, f j :=
    prod_pos fun j _ => (Nat.prime_of_mem_primeFactors (hf j)).pos
  have hrad : (∏ j, f j) ≤ n := by
    simpa only [trans (fun p => p)] using Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hnφ : n.totient * (∏ j, f j) = n * ∏ j, (f j - 1) := by
    simpa only [trans (fun p => p), trans (fun p => p-1)] using Nat.totient_mul_prod_primeFactors n
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hbase]
    exact (prod_le_prod (fun j _ => hg j)).trans hrad
  · rw [← hphi]
    apply Nat.le_of_mul_le_mul_right _ hpos
    rw [hnφ, mul_comm n]
    exact Nat.mul_le_mul (prod_le_prod fun j _ => Nat.sub_le_sub_right (hg j) 1) hrad
  · have hsc : (∏ p ∈ n.primeFactors, score p) ≤ weight i k * 1000^(n.primeFactors.card-k) := by
      rw [trans score, show 1000 = score 2 by rfl, ← padded_prod score i hk]
      exact prod_le_prod fun j _ => score_anti (hg j)
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 1000^(n.primeFactors.card-k))
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hk,
      ← prod_const (s := n.primeFactors), ← prod_mul_distrib]
    have hscore : (∏ p ∈ n.primeFactors, Mirror.factor p * 1000) =
        ((∏ p ∈ n.primeFactors, score p):ℕ) := by
      rw [Nat.cast_prod]
      exact prod_congr rfl fun p hp => score_eq p (Nat.prime_of_mem_primeFactors hp)
    rw [hscore]
    exact_mod_cast hsc
  · have h (j) : (g j-1) * f j ≤ g j * (f j-1) := by
      rw [Nat.sub_mul, Nat.mul_sub, one_mul, mul_one]
      exact Nat.sub_le_sub_left (hg j) _
    have h' := prod_le_prod (s := univ) fun j _ => h j
    rw [prod_mul_distrib, prod_mul_distrib] at h'
    rw [← hphi, ← hbase]
    apply Nat.le_of_mul_le_mul_right _ hpos
    rw [mul_assoc, mul_assoc, hnφ, mul_left_comm _ n, mul_left_comm (∏ j, g j) n]
    exact Nat.mul_le_mul_left _ h'

end A36.Moment.Model
