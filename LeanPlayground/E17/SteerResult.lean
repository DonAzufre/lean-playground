module

public import LeanPlayground.E17.SteerMix
public import LeanPlayground.E17.SteerLaw
public import LeanPlayground.E17.ThreeGain
public import LeanPlayground.E17.DistanceRate

/-!
# A strict LOCC lower bound for the qutrit antisymmetric state

An auxiliary system of dimension 1+3n controls a joint measurement of n
input pairs. With n = 5461 the auxiliary system costs 14 singlets. The
ordinary extraction protocol provides these from 29 more inputs per
batch. Neither preshared entanglement nor a success promise is required.
-/

@[expose] public noncomputable section
namespace E17

namespace Weak

theorem steer_block (n k : ℕ) [NeZero n] (hn : 3*n+1 = 2^k) :
    Assisted 3 n k (@prob3 n) yield3 := by
  intro H _ _ T l f next
  let F (g : Guess n) := ∑ b, ((1/3:ℝ)^n * tilt g b ^ 2) * f (hits b)
  have he : (∑ z : Draw n, prob3 z * f (yield3 z)) = ((4:ℝ)^n)⁻¹ * ∑ g, F g := by
    simp only [Fintype.sum_prod_type, prob3, yield3, F, Finset.mul_sum, mul_assoc]
  rw [he]
  apply bank_convert_card (Option (Fin n × Fin 3)) (by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Nat.mul_comm, hn])
  apply steer (fun i (x : word 3 n × H) => encode n i x.1)
    (fun i x => u_unit _ _) (fun (g : Guess n) t y => guessCol g t y.1)
    (4^n) (by positivity) (fun t u y => bob_orth t u (symAt n y.1)) _ F
  intro g
  rw [steer_mix]
  exact read_three n g id (fun b => (1/3:ℝ)^n * tilt g b ^ 2) T f next

end Weak

open Weak in
theorem three_lower : (2760:ℝ)/5490 ≤ D 3 :=
  three_gain prob3 yield3 (steer_block 5461 14 (by decide)) prob3_nonneg
    (prob3_mass 5461) prob3_gain

theorem three_strict : (1:ℝ)/2 < LOCC 3 := by
  rw [LOCC_eq (by decide : 2 ≤ 3)]
  exact lt_of_lt_of_le (by norm_num) three_lower

end E17
