module

public import LeanPlayground.A36.PrimePower.Convolution
public import LeanPlayground.A36.Weight
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Recovering the two moments of a three-column block

Each row contains at most one nonzero entry. Record its value and
position. At each frequency, evaluating the coefficient polynomial at
one sums the modulated row values, and evaluating its derivative there
gives the first moment of the positions.
-/

@[expose] public section

namespace A36.Ternary

open PrimePower Finset Polynomial
open scoped Classical

/-- The only remaining problem on a nonempty block is to rule out two
moments with the indicated Fourier support restrictions. -/
def Obstruction (q d : ℕ) [NeZero q] : Prop :=
  ∀ {K : Type} [Field K] [CharP K 3] {w : K}, IsPrimitiveRoot w q →
    ∀ (T : ZMod q → ℕ), ∑ l, T l ≤ q * d →
    ∀ (x : ZMod q → K) (σ : ZMod q → ZMod 3), (∃ r, x r ≠ 0) →
      (∀ j, #{r : ZMod q | x r ≠ 0 ∧ σ r = j} ≤ q / 2) →
      (∀ l, T l ≤ 2 * d → ∑ r, x r * w ^ (l.val * r.val) = 0) →
      (∀ l, T l ≤ d → ∑ r, (x r * (↑(σ r).val : K)) * w ^ (l.val * r.val) = 0) →
      False

variable {K : Type} [Field K]

private theorem single_position (v : ZMod 3 → K) (h : weight v ≤ 1) :
    ∃ j, ∀ i, v i ≠ 0 → i = j := by
  by_cases hn : ∃ j, v j ≠ 0
  · obtain ⟨j, hj⟩ := hn
    refine ⟨j, fun i hi => card_le_one_iff.mp h ?_ ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _, hi⟩
    · exact mem_filter.mpr ⟨mem_univ _, hj⟩
  · exact ⟨0, fun i hi => (hn ⟨i, hi⟩).elim⟩

private theorem moments {P : K[X]} {k : ℕ} (hk : (X - 1) ^ k ∣ P) :
    (1 ≤ k → P.eval 1 = 0) ∧ (2 ≤ k → (derivative P).eval 1 = 0) := by
  have hroot (Q : K[X]) {a : ℕ} (ha : (X - 1) ^ a ∣ Q) (h : 1 ≤ a) :
      Q.eval 1 = 0 := by
    have hd := (pow_dvd_pow _ h).trans ha
    rw [pow_one, ← C_1, dvd_iff_isRoot] at hd
    exact hd
  exact ⟨hroot P hk, fun h =>
    hroot _ (pow_sub_one_dvd_derivative_of_pow_dvd hk) (by omega)⟩

/-- Extract the two moments and retain separate bounds for the three
column sizes. This also applies when the moments alone do not give
a contradiction. -/
theorem block_moments {q d : ℕ} [NeZero q] (hd : 0 < d) (w : K)
    (T : ZMod q → ℕ)
    (B : ZMod q → ZMod 3 → K) (hpos : ∃ r j, B r j ≠ 0)
    (hrow : ∀ r, weight (B r) ≤ 1)
    (hm : ∀ l : ZMod q, (X - 1) ^ ((d * 3 - T l) / d) ∣
      poly (fun j => ∑ r : ZMod q, B r j * w ^ (l.val * r.val))) :
    ∃ (x : ZMod q → K) (σ : ZMod q → ZMod 3), (∃ r, x r ≠ 0) ∧
      (∀ j, #{r : ZMod q | x r ≠ 0 ∧ σ r = j} ≤ weight (fun r => B r j)) ∧
      (∀ l, T l ≤ 2 * d → ∑ r, x r * w ^ (l.val * r.val) = 0) ∧
      (∀ l, T l ≤ d → ∑ r, (x r * (↑(σ r).val : K)) * w ^ (l.val * r.val) = 0) := by
  choose σ hσ using fun r => single_position (B r) (hrow r)
  let x (r : ZMod q) := B r (σ r)
  have hx : ∃ r, x r ≠ 0 := by
    obtain ⟨r, j, hj⟩ := hpos
    exact ⟨r, by rwa [hσ r j hj] at hj⟩
  have hcol' (j : ZMod 3) : #{r | x r ≠ 0 ∧ σ r = j} ≤ weight (fun r => B r j) := by
    apply card_le_card
    intro r hr
    obtain ⟨hrx, rfl⟩ := (mem_filter.mp hr).2
    exact mem_filter.mpr ⟨mem_univ _, hrx⟩
  have hp (l : ZMod q) :
      poly (fun j => ∑ r : ZMod q, B r j * w ^ (l.val * r.val)) =
      ∑ r : ZMod q, C (x r * w ^ (l.val * r.val)) * X ^ (σ r).val := by
    simp only [poly, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_eq_single_of_mem (σ r) (mem_univ _) fun i _ hi => ?_
    rw [show B r i = 0 from by_contra fun hn => hi (hσ r i hn), zero_mul, map_zero, zero_mul]
  refine ⟨x, σ, hx, hcol', ?_, ?_⟩
  · intro l hl
    have h := (moments (hm l)).1 ((Nat.le_div_iff_mul_le hd).mpr (by omega))
    simpa only [hp, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one] using h
  · intro l hl
    have h := (moments (hm l)).2 ((Nat.le_div_iff_mul_le hd).mpr (by omega))
    simpa only [hp, derivative_sum, derivative_C_mul_X_pow, eval_finsetSum,
      eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, mul_right_comm] using h

/-- Multiplicities from a Fourier support of size at most `q * d` exclude
any nonempty sparse block of length three. -/
theorem block [CharP K 3] {q d : ℕ} [NeZero q] (hcore : Obstruction q d)
    (hd : 0 < d) {w : K} (hw : IsPrimitiveRoot w q)
    (T : ZMod q → ℕ) (hsum : ∑ l, T l ≤ q * d)
    (B : ZMod q → ZMod 3 → K) (hpos : ∃ r j, B r j ≠ 0)
    (hrow : ∀ r, weight (B r) ≤ 1)
    (hcol : ∀ j, weight (fun r => B r j) ≤ q / 2)
    (hm : ∀ l : ZMod q, (X - 1) ^ ((d * 3 - T l) / d) ∣
      poly (fun j => ∑ r : ZMod q, B r j * w ^ (l.val * r.val))) : False := by
  obtain ⟨x, σ, hx, hs, h0, h1⟩ := block_moments hd w T B hpos hrow hm
  exact hcore hw T hsum x σ hx (fun j => (hs j).trans (hcol j)) h0 h1

end A36.Ternary
