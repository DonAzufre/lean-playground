module

public import LeanPlayground.E17.BellBank
public import LeanPlayground.E17.Collect

/-!
# Preparing singlets in arbitrary input dimension

Each dimension reduction retains one third of its inputs. This is below
the success probability even at the last step. For each fixed dimension
the number of steps is finite, so their error budgets can be made to sum
to an arbitrarily small value.
-/

@[expose] public noncomputable section
namespace E17.Weak.Lift

open Filter

private theorem step_win {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, 1 - ε ≤ win (fraction d) (3 * m) m := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq : 1 / 3 < fraction d := by
    rw [fraction, lt_div_iff₀ (by linarith : 0 < (d : ℝ))]
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (win_eventually (by norm_num) hq (fraction_bounds hd).2 he)
  filter_upwards [eventually_ge_atTop N] with m hm
  have h := hN (3 * m) (by omega)
  rw [show (1 : ℝ) / 3 * ↑(3 * m) = m by push_cast; ring, Nat.floor_natCast] at h
  exact h

/-- Preserve the continuation and add at most `ε` to its existing
nonnegative error allowance. -/
private theorem seed_aux {d k : ℕ} (hd : 2 ≤ d) (hk : 0 < k) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ {J : Type} [Fintype J] [DecidableEq J] (T : Bi J)
      (l : ℕ) (s δ : ℝ), 0 ≤ δ → Score l (par (copies 2 (k * b)) T) s →
        (2 : ℝ) ^ l * (1 - δ) ≤ s →
        ∃ t, Score l (par (copies d (3 ^ (d - 2) * (k * b))) T) t ∧
          (2 : ℝ) ^ l * (1 - (δ + ε)) ≤ t := by
  induction d, hd using Nat.le_induction generalizing ε with
  | base =>
    refine Eventually.of_forall fun b => ?_
    intro J _ _ T l s δ _ hs hl
    rw [show 3 ^ (2 - 2) * (k * b) = k * b by simp]
    refine ⟨s, hs, ?_⟩
    exact (mul_le_mul_of_nonneg_left (by linarith : 1 - (δ + ε) ≤ 1 - δ)
      (by positivity)).trans hl
  | succ d hd ih =>
    have hε : 0 < ε / 2 := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1 (step_win hd hε)
    filter_upwards [ih _ hε, eventually_ge_atTop N] with b hb hn
    intro J _ _ T l s δ hδ hs hl
    obtain ⟨t, ht, hle⟩ := hb T l s δ hδ hs hl
    let m := 3 ^ (d - 2) * (k * b)
    have hm : N ≤ m := hn.trans ((Nat.le_mul_of_pos_left b hk).trans
      (Nat.le_mul_of_pos_left _ (by positivity)))
    have hw := hN m hm
    have hp := fraction_bounds hd
    have hprob := win_bounds hp.1.le hp.2 (3 * m) m
    have hex : 3 ^ (d + 1 - 2) * (k * b) = 3 * m := by
      rw [show d + 1 - 2 = d - 2 + 1 by omega, pow_succ', mul_assoc]
    rw [hex]
    refine ⟨_, collect_aux hd (3 * m) m T ht, ?_⟩
    apply le_trans _ (mul_le_mul_of_nonneg_left hle hprob.1)
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [hw, mul_le_mul_of_nonneg_right hprob.2 (add_nonneg hδ hε.le)]

/-- For every fixed dimension and positive batch multiplier, obtain the
required supply of singlets using half of the error budget. -/
theorem seed {d k : ℕ} (hd : 2 ≤ d) (hk : 0 < k) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ {J : Type} [Fintype J] [DecidableEq J] (T : Bi J)
      (l : ℕ) (s : ℝ), Score l (par (copies 2 (k * b)) T) s →
        (2 : ℝ) ^ l * (1 - ε / 2) ≤ s →
        ∃ t, Score l (par (copies d (3 ^ (d - 2) * (k * b))) T) t ∧
          (2 : ℝ) ^ l * (1 - ε) ≤ t := by
  filter_upwards [seed_aux hd hk (ε / 2) (by positivity)] with b hb
  intro J _ _ T l s hs hl
  simpa only [add_halves] using hb T l s (ε / 2) (by positivity) hs hl

end E17.Weak.Lift
