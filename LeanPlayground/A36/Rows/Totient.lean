module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Interval.Finset.Fin

/-!
# Least prime, remaining order and totient for five prime divisors

A componentwise lower bound for the ordered prime divisors of `n`
gives lower bounds for `n / n.minFac` and `n.totient / n`. The numerical
bounds below use consecutive primes and are attained at their product.
-/

@[expose] public section

namespace A36.Rows

open Finset

variable {n : ℕ}

private theorem least_le {q : ℕ} (h : q ∈ n.primeFactors) : n.minFac ≤ q :=
  Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors h).two_le (Nat.dvd_of_mem_primeFactors h)

/-- Compare each prime to a lower bound in the Euler product and compare
the last four primes to bound the order remaining after removing one copy
of the smallest prime. -/
private theorem compare_five (hc : n.primeFactors.card = 5) (g : Fin 5 → ℕ)
    (hg : ∀ i, g i ≤ n.primeFactors.orderEmbOfFin hc i) :
    (∏ i : Fin 4, g i.succ) ≤ n / n.minFac ∧
    (∏ i, (g i - 1)) * n ≤ (∏ i, g i) * n.totient := by
  let f := n.primeFactors.orderEmbOfFin hc
  have hf (i) : f i ∈ n.primeFactors := orderEmbOfFin_mem _ hc i
  constructor
  · have hn : 0 < n := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp (hf 0)).2.2
    have hd := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
    rw [← map_orderEmbOfFin_univ _ hc, prod_map, Fin.prod_univ_succ] at hd
    rw [Nat.le_div_iff_mul_le (Nat.minFac_pos _), mul_comm]
    exact (Nat.mul_le_mul (least_le (hf 0)) (prod_le_prod fun i _ => hg i.succ)).trans hd
  · have h (i : Fin 5) : (g i - 1) * f i ≤ g i * (f i - 1) := by
      rw [Nat.sub_mul, Nat.mul_sub, one_mul, mul_one]
      exact Nat.sub_le_sub_left (hg i) _
    have hp := prod_le_prod (s := univ) (fun i _ => h i)
    rw [prod_mul_distrib, prod_mul_distrib] at hp
    have hpos : 0 < ∏ q ∈ n.primeFactors, q := prod_pos fun _ hq =>
      (Nat.prime_of_mem_primeFactors hq).pos
    apply Nat.le_of_mul_le_mul_right _ hpos
    rw [mul_assoc, mul_assoc, Nat.totient_mul_prod_primeFactors, ← map_orderEmbOfFin_univ _ hc,
      prod_map, prod_map, mul_left_comm _ n, mul_left_comm (∏ i, g i) n]
    exact Nat.mul_le_mul_left _ hp

/-- The arithmetic progression of odd numbers gives uniform symbolic bounds. -/
theorem five_progression (hc : n.primeFactors.card = 5) (hp : 3 ≤ n.minFac) :
    (∏ i : Fin 4, (n.minFac + 2*i.succ.val)) ≤ n / n.minFac ∧
    (∏ i : Fin 5, (n.minFac + 2*i.val - 1)) * n ≤
      (∏ i : Fin 5, (n.minFac + 2*i.val)) * n.totient := by
  refine compare_five hc (fun i => n.minFac + 2*i.val) ?_
  let f := n.primeFactors.orderEmbOfFin hc
  have hf (i) : f i ∈ n.primeFactors := orderEmbOfFin_mem _ hc i
  have ho (i) : f i % 2 = 1 := by
    have hi := hp.trans (least_le (hf i))
    exact (Nat.prime_of_mem_primeFactors (hf i)).eq_two_or_odd.resolve_left (by omega)
  intro i
  change n.minFac + 2*i.val ≤ f i
  induction i using Fin.induction with
  | zero => simpa using least_le (hf 0)
  | succ i ih =>
    have h := f.strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
    have h₀ := ho i.castSucc
    have h₁ := ho i.succ
    simp only [Fin.val_castSucc, Fin.val_succ] at *
    omega

private theorem numeric_five (hc : n.primeFactors.card = 5) (g : Fin 5 → ℕ)
    (hp : g 0 ≤ n.minFac) (M A B : ℕ)
    (hcount : ∀ i, ((range (g i)).filter fun q => q.Prime ∧ g 0 ≤ q).card ≤ i.val)
    (hm : (∏ i : Fin 4, g i.succ) = M)
    (he : A * (∏ i, g i) = B * (∏ i, (g i - 1)))
    (hpos : 0 < ∏ i, g i) :
    M ≤ n / n.minFac ∧ A*n ≤ B*n.totient := by
  have hg (i : Fin 5) : g i ≤ n.primeFactors.orderEmbOfFin hc i := by
    by_contra! h
    let f := n.primeFactors.orderEmbOfFin hc
    have hs : (Iic i).map f.toEmbedding ⊆
        (range (g i)).filter (fun q => q.Prime ∧ g 0 ≤ q) := by
      intro q hq
      obtain ⟨l, hl, rfl⟩ := mem_map.mp hq
      have hl' : f l ∈ n.primeFactors := orderEmbOfFin_mem _ hc l
      exact mem_filter.mpr ⟨mem_range.mpr ((f.monotone (mem_Iic.mp hl)).trans_lt h),
        Nat.prime_of_mem_primeFactors hl', hp.trans (least_le hl')⟩
    have hcard := (card_le_card hs).trans (hcount i)
    rw [card_map, Fin.card_Iic] at hcard
    omega
  obtain ⟨hsize, hr⟩ := compare_five hc g hg
  refine ⟨hm ▸ hsize, Nat.le_of_mul_le_mul_right ?_ hpos⟩
  rw [mul_right_comm A, he, mul_assoc, mul_right_comm B, mul_assoc]
  exact Nat.mul_le_mul_left _ hr

theorem five_3 (hc : n.primeFactors.card = 5) (hp : 3 ≤ n.minFac) :
    5005 ≤ n / n.minFac ∧ 384*n ≤ 1001*n.totient :=
  numeric_five hc ![3, 5, 7, 11, 13] hp _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem five_5 (hc : n.primeFactors.card = 5) (hp : 5 ≤ n.minFac) :
    17017 ≤ n / n.minFac ∧ 9216*n ≤ 17017*n.totient :=
  numeric_five hc ![5, 7, 11, 13, 17] hp _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem five_7 (hc : n.primeFactors.card = 5) (hp : 7 ≤ n.minFac) :
    46189 ≤ n / n.minFac ∧ 207360*n ≤ 323323*n.totient :=
  numeric_five hc ![7, 11, 13, 17, 19] hp _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem five_11 (hc : n.primeFactors.card = 5) (hp : 11 ≤ n.minFac) :
    96577 ≤ n / n.minFac ∧ 69120*n ≤ 96577*n.totient :=
  numeric_five hc ![11, 13, 17, 19, 23] hp _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem five_13 (hc : n.primeFactors.card = 5) (hp : 13 ≤ n.minFac) :
    215441 ≤ n / n.minFac ∧ 2128896*n ≤ 2800733*n.totient :=
  numeric_five hc ![13, 17, 19, 23, 29] hp _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem five_17 (hc : n.primeFactors.card = 5) (hp : 17 ≤ n.minFac) :
    392863 ≤ n / n.minFac ∧ 5322240*n ≤ 6678671*n.totient :=
  numeric_five hc ![17, 19, 23, 29, 31] hp _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem five_19 (hc : n.primeFactors.card = 5) (hp : 19 ≤ n.minFac) :
    765049 ≤ n / n.minFac ∧ 11975040*n ≤ 14535931*n.totient :=
  numeric_five hc ![19, 23, 29, 31, 37] hp _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem five_23 (hc : n.primeFactors.card = 5) (hp : 23 ≤ n.minFac) :
    1363783 ≤ n / n.minFac ∧ 26611200*n ≤ 31367009*n.totient :=
  numeric_five hc ![23, 29, 31, 37, 41] hp _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem five_29 (hc : n.primeFactors.card = 5) (hp : 29 ≤ n.minFac) :
    2022161 ≤ n / n.minFac ∧ 50803200*n ≤ 58642669*n.totient :=
  numeric_five hc ![29, 31, 37, 41, 43] hp _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end A36.Rows
