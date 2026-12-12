module

public import LeanPlayground.E17.WeakBlock
public import LeanPlayground.E17.Seed
public import LeanPlayground.E17.FourGain
public import LeanPlayground.E17.DistanceRate

/-!
# A strict improvement over the single-pair rate in dimension four

Each group of 4095 data pairs uses a register of 12 singlets. We generate
the entire initial supply from 37 more inputs per group. Repetition gives
1386 output singlets per group with vanishing probability of a shortfall.
All resource costs are included in the input to the unassisted protocol.
-/

@[expose] public noncomputable section
namespace E17
open Filter
open scoped Topology

namespace Weak

theorem unassisted (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, block 4 (4132*b) (1386*b) ε := by
  have hb : Assisted 4 4095 12 (@weight 4095) yieldCount := weak_block 4095 12 (by decide)
  have ht := batchWin_eventually yieldCount weight_nonneg (weight_mass 4095)
    (by norm_num : (0:ℝ) < 1386) weight_gain (ε/2) (by positivity)
  filter_upwards [seed ε he, ht] with b hseed hwin
  have hf : ⌊(1386:ℝ) * b⌋₊ = 1386*b := by
    rw [← Nat.cast_ofNat (n := 1386), ← Nat.cast_mul, Nat.floor_natCast]
  rw [hf] at hwin
  have hs := hb.repeat_score (weight_mass 4095) b (1386*b)
  obtain ⟨t,h,ht⟩ := hseed _ _ _ hs (by
    rw [mul_comm (batchWin _ _ _ _)]
    exact mul_le_mul_of_nonneg_left hwin (by positivity))
  refine ⟨t, ?_, ht⟩
  rw [show 4132*b = 37*b + 4095*b by omega]
  exact (score_split _ _ _).mpr h

end Weak

theorem four_lower : (1386:ℝ)/4132 ≤ D 4 := Weak.four_gain Weak.unassisted

theorem four_strict : (1:ℝ)/3 < LOCC 4 := by
  rw [LOCC_eq (by decide : 2 ≤ 4)]
  exact lt_of_lt_of_le (by norm_num) four_lower

/-- The limit has a strict quantitative gap above one. -/
theorem limit_lower : (4158:ℝ)/4132 ≤ L := Weak.limit_gain Weak.unassisted

theorem limit_strict : 1 < L := lt_of_lt_of_le (by norm_num) limit_lower

theorem improved_convergence :
    (4158:ℝ)/4132 ≤ L ∧ L ≤ 2/Real.log 2 ∧
      Tendsto (fun d : ℕ => (d:ℝ) * LOCC d) atTop (𝓝 L) :=
  ⟨limit_lower, convergence.2.1, LOCC_convergence⟩

theorem improved_lower {d : ℕ} (hd : 4 ≤ d) :
    (4158:ℝ)/4132 / (d-1) ≤ LOCC d := by
  have hd' : 4 ≤ (d:ℝ) := by exact_mod_cast hd
  rw [LOCC_eq (by omega : 2 ≤ d), div_le_iff₀ (by linarith : 0 < (d:ℝ)-1), mul_comm]
  apply le_trans _ (distill_monotone (show 4 ∈ Set.Ici (2:ℕ) from by decide)
    (show d ∈ Set.Ici (2:ℕ) from by exact (by omega : 2 ≤ d)) hd)
  norm_num
  linarith only [four_lower]

end E17
