module

public import LeanPlayground.E17.Seed
public import LeanPlayground.E17.FourGain
public import LeanPlayground.E17.WeakRepeat
public import LeanPlayground.E17.DistanceRate

/-!
# Removing the initial Bell supply in dimension three

For every 5461 data pairs, use 29 further qutrit pairs to prepare
14 Bell pairs. Pooling the preparation and the final yields over many
batches makes the probability of either shortfall tend to zero.
-/

@[expose] public noncomputable section
namespace E17.Weak

open Filter

private theorem seed_three {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, 1 - ε ≤ win (fraction 2) (29 * b) (14 * b) := by
  have ht : Tendsto (fun b : ℕ => 29 * b) atTop atTop :=
    tendsto_atTop_mono (fun b => show b ≤ 29 * b by omega) tendsto_id
  have hw := win_eventually (by norm_num : (0:ℝ) ≤ 14 / 29)
    (by norm_num [fraction] : (14:ℝ) / 29 < fraction 2)
    (fraction_bounds (by decide : 2 ≤ 2)).2 he
  filter_upwards [ht.eventually hw] with b hb
  have hf : (14:ℝ) / 29 * ((29 * b : ℕ) : ℝ) = ((14 * b : ℕ) : ℝ) := by
    push_cast
    ring
  rwa [hf, Nat.floor_natCast] at hb

/-- A batch with mean yield above 2760 beats one half even after paying
for all of the initial entanglement. -/
theorem three_gain {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (y : Ω → ℕ)
    (h : Assisted 3 5461 14 p y) (hp : ∀ z, 0 ≤ p z) (hm : ∑ z, p z = 1)
    (hy : (2760:ℝ) < ∑ z, p z * (y z : ℝ)) : (2760:ℝ) / 5490 ≤ D 3 := by
  suffices hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop, block 3 (5490*b) (2760*b) ε by
    simpa only [Nat.cast_ofNat] using
      rate_of_batches (by decide : 2 ≤ 3) (by decide : 0 < 5490) hb
  intro ε he
  have hε : 0 < ε / 2 := by positivity
  have ht := batchWin_eventually y hp hm (by norm_num : (0:ℝ) < 2760) hy _ hε
  filter_upwards [seed_three hε, ht] with b hseed hwin
  have hf : ⌊(2760:ℝ) * b⌋₊ = 2760*b := by
    rw [← Nat.cast_ofNat (n := 2760), ← Nat.cast_mul, Nat.floor_natCast]
  rw [hf] at hwin
  have hs := collect_aux (by decide : 2 ≤ 2) (29*b) (14*b) _
    (h.repeat_score hm b (2760*b))
  rw [show 5490*b = 29*b + 5461*b by omega]
  refine ⟨_, (score_split _ _ _).mpr hs, ?_⟩
  rw [← mul_assoc, mul_comm _ (1-ε)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hf₂ := fraction_bounds (by decide : 2 ≤ 2)
  have hw := win_bounds hf₂.1.le hf₂.2 (29*b) (14*b)
  linarith only [hseed, mul_le_mul_of_nonneg_left hwin hw.1,
    mul_le_mul_of_nonneg_right hw.2 hε.le]

end E17.Weak
