module

public import LeanPlayground.A36.Moment.Comparison
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer certificate for six through twelve prime factors

The rows use the smallest prime 3, 5, 7, 11, 13 and the remaining
case of smallest prime at least 17. Each row is tested at seven cardinalities.
The common lower bound 500 for the square root of the order suffices.
The certificate compares integers after clearing all denominators.
-/

@[expose] public noncomputable section

namespace A36.Moment.Model

open Finset

/-- Numerator and denominator of the maximum possible density.
In the last row the maximum is relaxed to one half. -/
def numer (i : ℕ) := if i = 5 then ref i else ref i - 1

def denom (i : ℕ) := 2 * ref i

private abbrev Valid (i k : ℕ) :=
  let L := numer i
  let R := denom i
  let C := 2 * R - L
  let Z := 1000^k
  250000 ≤ order i k ∧ 0 < R ∧ 2*L ≤ R ∧
  order i k * (500*Z*C*L^2 + Z*C^2*L + 125*weight i k*R^3) <
    phi i k * (125*Z*C^2*R)

private theorem all_valid : ∀ i : Fin 6, ∀ j : Fin 7, Valid i.val (j.val+6) := by
  decide +kernel

private theorem valid {i k : ℕ} (hi : i < 6) (hk : 6 ≤ k) (hk' : k ≤ 12) : Valid i k := by
  have h := all_valid ⟨i,hi⟩ ⟨k-6,by omega⟩
  change Valid i (k-6+6) at h
  rwa [Nat.sub_add_cancel hk] at h

theorem half {i : ℕ} (hi : i < 6) : (numer i:ℝ)/denom i ≤ 1/2 := by
  obtain ⟨_,hR,hL,_⟩ := valid hi (k := 6) le_rfl (by decide)
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hR) (by norm_num), one_mul, mul_comm]
  exact_mod_cast hL

private def cost (a s d : ℝ) := a^2/(2-a)+a/s+d/(1-a/2)^2

private theorem monotone {a A s d D : ℝ} (ha : 0 ≤ a) (hA : a ≤ A)
    (hh : A ≤ 1/2) (hs : 500 ≤ s) (hD : 0 ≤ D) (hd : d ≤ D) :
    cost a s d ≤ cost A 500 D := by
  have hpos : 0 ≤ A := ha.trans hA
  have h₁ : 0 < 1-A/2 := by linarith
  have h₂ : 0 < 1-a/2 := by linarith
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact div_le_div₀ (sq_nonneg _) ((sq_le_sq₀ ha hpos).mpr hA) (by linarith) (by linarith)
  · exact div_le_div₀ hpos hA (by norm_num) hs
  · exact div_le_div₀ hD hd (sq_pos_of_pos h₁) ((sq_le_sq₀ h₁.le h₂.le).mpr (by linarith))

private theorem algebra {N F L R Z W : ℝ} (hN : 0 < N) (hR : 0 < R)
    (hL : 2*L ≤ R) (hZ : 0 < Z)
    (h : N*(500*Z*(2*R-L)*L^2 + Z*(2*R-L)^2*L + 125*W*R^3) <
      F*(125*Z*(2*R-L)^2*R)) :
    cost (L/R) 500 (W/(16*Z)) < F/(4*N) := by
  have hC : 0 < 2*R-L := by linarith
  rw [cost, show 2-L/R = (2*R-L)/R by field_simp,
    show 1-L/R/2 = (2*R-L)/(2*R) by field_simp]
  generalize 2*R-L = C at hC h ⊢
  field_simp
  linarith only [h]

private theorem check_row {i k : ℕ} (h : Valid i k) :
    cost ((numer i:ℝ)/denom i) 500 ((weight i k:ℝ)/(16*1000^k)) <
      (phi i k:ℝ)/(4*order i k) := by
  obtain ⟨hN,hR,hL,h⟩ := h
  have hN' : 0 < order i k := by omega
  refine algebra (Nat.cast_pos.mpr hN') (Nat.cast_pos.mpr hR) (by exact_mod_cast hL)
    (by positivity) ?_
  have hc : ((2*denom i - numer i:ℕ):ℝ) = 2*(denom i:ℝ) - numer i := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [← hc]
  exact_mod_cast h

theorem certificate {n i : ℕ} (hn : 0 < n) (hmin : ref i ≤ n.minFac) (hi : i < 6)
    (hk : 6 ≤ n.primeFactors.card) (hk' : n.primeFactors.card ≤ 12)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ (numer i:ℝ)/denom i) :
    a^2/(2-a)+a/Real.sqrt n+((∏ p ∈ n.primeFactors, Mirror.factor p)/16)/(1-a/2)^2 <
      (n.totient:ℝ)/(4*n) := by
  have hv := valid hi hk hk'
  obtain ⟨hN,_,hB,hφ⟩ := Model.compare hn hmin (by omega) (le_refl n.primeFactors.card)
  rw [Nat.sub_self, pow_zero, mul_one] at hN hφ
  have hs : 500 ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    norm_num
    exact_mod_cast hv.1.trans hN
  have hd : (∏ p ∈ n.primeFactors, Mirror.factor p)/16 ≤
      (weight i n.primeFactors.card:ℝ)/(16*1000^n.primeFactors.card) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hB]
  refine (monotone ha ha' (half hi) hs (by positivity) hd).trans_lt
    ((check_row hv).trans_le ?_)
  have hN' : 0 < order i n.primeFactors.card := lt_of_lt_of_le (by decide) hv.1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hφ' : (phi i n.primeFactors.card:ℝ)*n ≤
      (order i n.primeFactors.card:ℝ)*n.totient := by exact_mod_cast hφ
  linarith only [hφ']

end A36.Moment.Model
