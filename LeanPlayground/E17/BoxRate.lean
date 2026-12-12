module

public import LeanPlayground.E17.BoxReverse
public import LeanPlayground.E17.BoxAchieve
public import LeanPlayground.E17.BoxOperational
public import LeanPlayground.E17.Strict

/-!
# Exact rate under a restriction on Alice's first message

The upper bound for arbitrary first instruments with coordinate-wise
column restrictions is attained asymptotically by independent subset
measurements followed by an unrestricted protocol on retained pairs.
-/
@[expose] public noncomputable section
namespace E17.Box
open Filter

theorem rate_eq {d c : ℕ} (hc : 2 ≤ c) (hd : c < d) :
    rate (frontBlock d c) = (((c:ℝ)-1)/(d-1)) * LOCC c := by
  rw [LOCC_eq hc]
  apply le_antisymm (upper hc hd)
  have hc' : 2 ≤ (c:ℝ) := by exact_mod_cast hc
  have hd' : (c:ℝ) < d := by exact_mod_cast hd
  have hp : 0 < ((c:ℝ)-1)/(d-1) := div_pos (by linarith) (by linarith)
  have hp' : ((c:ℝ)-1)/(d-1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  refine rate_transfer (ok' := block c) hp hp' (rate_bddAbove (d := d) ?_) ?_
  · rintro n k δ ⟨s,hs,he⟩
    exact block_converse (hc.trans hd.le) n k δ ⟨s,hs.score,he⟩
  intro q hq hqp ε hε
  filter_upwards [win_eventually hq.le hqp hp' (show 0 < ε/2 by positivity)] with n hn
  rintro k ⟨s, hs, hle⟩
  refine ⟨_, collect_front hc hd hs, ?_⟩
  obtain ⟨hw,hw'⟩ := win_bounds hp.le hp' n ⌊q*n⌋₊
  apply le_trans _ (mul_le_mul_of_nonneg_left hle hw)
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith only [hn, mul_le_mul_of_nonneg_right hw' hε.le]

theorem operational_rate {d c : ℕ} (hc : 2 ≤ c) (hd : c < d) :
    fixedRate (frontPrepares d c) = (((c:ℝ)-1)/(d-1)) * LOCC c :=
  (fixedRate_eq (hc.trans hd.le)).trans (rate_eq hc hd)

theorem rate_lt {d c : ℕ} (hc : 2 ≤ c) (hd : c < d) :
    fixedRate (frontPrepares d c) < LOCC d := by
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hc.trans hd.le
  rw [operational_rate hc hd, div_mul_eq_mul_div, div_lt_iff₀ (by linarith), mul_comm (LOCC d)]
  exact LOCC_strict hc (hc.trans hd.le) hd

theorem binary_rate {d : ℕ} (hd : 2 < d) :
    fixedRate (frontPrepares d 2) = 1/((d:ℝ)-1) := by
  rw [operational_rate le_rfl hd, LOCC_eq (by decide : 2 ≤ 2), distill_two]
  norm_num

end E17.Box
