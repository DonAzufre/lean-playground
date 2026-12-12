module

public import LeanPlayground.A36.Moment.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # Uniform numerical bounds from thirteen distinct odd primes -/

@[expose] public section

namespace A36.Moment

open Finset Model

theorem large_bounds {n : ℕ} (ho : Odd n) (h13 : 13 ≤ n.primeFactors.card) :
    6500000000000000 ≤ n ∧ 1800000000000000 ≤ n.totient ∧
    (∏ p ∈ n.primeFactors, Mirror.factor p)/16 ≤ (266/1000000:ℝ) ∧
    (2:ℝ)^n.primeFactors.card / n ≤ 13/10^13 := by
  have hn : 0 < n := ho.pos
  have hn₁ : n ≠ 1 := by
    rintro rfl
    simp at h13
  have hmin : ref 0 ≤ n.minFac := by
    change 3 ≤ n.minFac
    have := (Nat.minFac_prime hn₁).two_le
    obtain ⟨k,hk⟩ := ho.of_dvd_nat (Nat.minFac_dvd n)
    omega
  obtain ⟨hN,hφ,hB,_⟩ := Model.compare hn hmin (by decide) h13
  have hlo : 6500000000000000 ≤ order 0 13 := by decide +kernel
  refine ⟨?_, le_trans (by decide +kernel : 1800000000000000 ≤ phi 0 13) hφ, ?_, ?_⟩
  · exact hlo.trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans hN)
  · have hsc : weight 0 13 = 4251693016793743360000000000000000000 := by decide +kernel
    rw [hsc] at hB
    norm_num at hB
    linarith only [hB]
  · rw [div_le_div_iff₀ (show 0 < (n:ℝ) by positivity) (by positivity)]
    have hs : 2^13 * 10^13 ≤ 13 * order 0 13 := by decide +kernel
    have H : 2^n.primeFactors.card * 10^13 ≤ 13*n := by
      refine le_trans ?_ (Nat.mul_le_mul_left _ hN)
      rw [← Nat.mul_assoc, show 2^n.primeFactors.card = 2^13 * 2^(n.primeFactors.card-13)
        by rw [← pow_add, Nat.add_sub_of_le h13], Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ hs
    exact_mod_cast H

end A36.Moment
