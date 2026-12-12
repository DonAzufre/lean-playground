module

public import LeanPlayground.E17.LiftSize
public import LeanPlayground.E17.LiftRepeat
public import LeanPlayground.E17.LiftSeed
public import LeanPlayground.E17.FourGain

/-!
# Transferring the rate after paying the seed cost

For a block of size n using k singlets the total cost is n + 3^(d−1) k
input pairs. We use only whole blocks and discard at most one block's
worth of surplus inputs. One half of the error budget goes to preparing
the initial singlets. The other half covers the random number of retained
pairs and the final protocol on these pairs.
-/

@[expose] public noncomputable section
namespace E17.Weak.Lift
open Filter

variable {d n k : ℕ} {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {y : Ω → ℕ}

/-- Shrinking the argument of the error tolerance preserves the rate. -/
private theorem half_rate (d : ℕ) :
    rate (fun n k ε => block d n k (ε/2)) = D d := by
  suffices ∀ r, Achievable (fun n k ε => block d n k (ε/2)) r ↔ Achievable (block d) r by
    simp only [D, rate, this]
  intro r
  constructor
  · rintro ⟨hr, h⟩
    refine ⟨hr, fun ε he => ?_⟩
    simpa only [show 2*ε/2 = ε by ring] using h (2*ε) (by positivity)
  · rintro ⟨hr, h⟩
    exact ⟨hr, fun ε he => h (ε/2) (by positivity)⟩

private theorem transfer_batches
    (hd : 2 ≤ d) (hk : 0 < k) (h : Produces d n k p y)
    (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1)
    {z : ℝ} (hz : 0 < z) (hzm : z < ∑ i, p i * (y i : ℝ)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ l, block d ⌊z*b⌋₊ l (ε/4) → block (d+1) (cost d n k*b) l ε := by
  filter_upwards [seed (show 2 ≤ d+1 by omega) hk ε he,
    batchWin_eventually y hp hm hz hzm (ε/4) (by positivity)] with b hseed hwin
  rintro l ⟨s, ht, hl⟩
  have hs := h.repeat_score hd hm b _ ht
  have hw := batchWin_bounds y hp hm b ⌊z*b⌋₊
  have hscore : (2:ℝ)^l * (1-ε/2) ≤ batchWin p y b ⌊z*b⌋₊ * s := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hl hw.1)
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith only [hwin, mul_le_mul_of_nonneg_right hw.2 he.le]
  obtain ⟨t,hb,hh⟩ := hseed _ _ _ hs hscore
  refine ⟨t, ?_, hh⟩
  rw [cost, Nat.add_mul, Nat.mul_assoc, score_split]
  rwa [show d+1-2 = d-1 by omega] at hb

theorem transfer (hd : 2 ≤ d) (hk : 0 < k) (hn : 0 < n)
    (h : Produces d n k p y) (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1)
    {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    (hx' : x * cost d n k < ∑ i, p i * (y i : ℝ)) :
    x * D d ≤ D (d+1) := by
  have hd' : 2 ≤ d+1 := by omega
  rw [← half_rate]
  apply rate_transfer hx hx1 (rate_bddAbove (block_converse hd'))
  intro q hq hqx ε he
  let C : ℕ := cost d n k
  have hc : 0 < (C:ℝ) := Nat.cast_pos.mpr (by unfold C cost; omega)
  let z := x * (C:ℝ)
  have hz : 0 < z := mul_pos hx hc
  have ht := tendsto_nat_floor_mul_atTop (C:ℝ)⁻¹ (by positivity)
  have hg : Tendsto (fun r : ℕ => (x-q) * r) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hqx)
  filter_upwards [ht.eventually (transfer_batches hd hk h hp hm hz hx' he),
    hg.eventually (eventually_ge_atTop z)] with r hb hg'
  intro l hl
  let b := ⌊(C:ℝ)⁻¹ * r⌋₊
  have hin : C*b ≤ r := by
    have hf : (b:ℝ) ≤ (C:ℝ)⁻¹ * r := Nat.floor_le (by positivity)
    have hcf := mul_le_mul_of_nonneg_left hf hc.le
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hcf
    exact_mod_cast hcf
  have hout : ⌊q*r⌋₊ ≤ ⌊z*b⌋₊ := by
    apply Nat.floor_mono
    have hf : (C:ℝ)⁻¹ * r - 1 ≤ (b:ℝ) := (Nat.sub_one_lt_floor _).le
    have hm' := mul_le_mul_of_nonneg_left hf hz.le
    rw [mul_sub, ← mul_assoc, show z * (C:ℝ)⁻¹ = x by unfold z; field_simp] at hm'
    linarith only [hm', hg']
  apply pad_block hd' hin
  apply hb
  rw [show ε / 4 = ε / 2 / 2 by ring]
  exact pad_block hd hout hl

end E17.Weak.Lift
