module

public import LeanPlayground.E17.MergeBlock
public import LeanPlayground.E17.MergeRate
public import LeanPlayground.E17.MergeSeed
public import LeanPlayground.E17.MergeTypical
public import LeanPlayground.E17.MergeSignal

/-!
# Coherent compression as an unassisted rate inequality

The tail probability and the ratio of the retained rank to the size of
the Bell bank can both be made smaller than η²/16. This leaves a loss of
at most η from decoding, in addition to the factor 1−η used to compare
scores. The quota shortfall and the error in the continuation are separate.
-/

@[expose] public noncomputable section
namespace E17.Merge
open Estimate Filter

private theorem allowance {ε w s : ℝ} (l : ℕ) (he : 0 < ε) (he' : ε ≤ 1)
    (hw : 1-ε/8 ≤ w) (hs : (2:ℝ)^l * (1-ε/2) ≤ s) :
    (2:ℝ)^l * (1-ε) ≤
      (1-ε/8) * (w * s) - (2:ℝ)^l / (ε/8) * (16*((ε/8)^2/16)) := by
  have a : 0 ≤ 1-ε/8 := by linarith
  have b : 0 ≤ 1-ε/2 := by linarith
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul hw hs (by positivity) (a.trans hw)) a
  refine le_trans ?_ (sub_le_sub h (le_refl _))
  have u : (2:ℝ)^l / (ε/8) * (16*((ε/8)^2/16)) = (2:ℝ)^l * (ε/8) := by
    field_simp
  rw [u]
  have t : 1-ε ≤ (1-ε/8)^2*(1-ε/2)-ε/8 := by
    nlinarith [mul_nonneg (sq_nonneg ε) b]
  linarith only [mul_le_mul_of_nonneg_left t (show 0 ≤ (2:ℝ)^l by positivity)]

theorem assisted {d k : ℕ} (hk : 2 ≤ k) (hd : k < d)
    {r : ℝ} (hr : 0 < r) (hr' : r < ((d:ℝ)-2)/(d-1)) :
    AssistedTransfer d k (keepProb d k r) (mergeCost d r) := by
  intro q hq hq' z hz ε he
  by_cases he' : ε ≤ 1
  · have hη : 0 < ε/8 := by positivity
    have hδ : 0 < (ε/8)^2/16 := by positivity
    filter_upwards [typical (by omega : 3 ≤ d) hr hr' hz _ hδ,
      win_eventually hq.le hq' (keep_bounds hk hd hr hr').2 hη] with n hn hw
    obtain ⟨S, heS, hcS⟩ := hn
    rintro l ⟨s, hs, hsl⟩
    obtain ⟨t, ht, hu⟩ := compressed_block hk hd hr hr' (signal_gram hk hd hr hr') hδ hη
      (by linarith) S heS hcS hs
    exact ⟨t, ht, (allowance l he he' hw hsl).trans hu⟩
  · exact Eventually.of_forall fun _ l _ => ⟨0, .giveUp _,
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)⟩

/-- The assisted protocol can always pay its entanglement cost by
distilling a separate part of the same input. -/
theorem transition : Transition := by
  intro d k hk hd r hr hr'
  have hd' : 2 ≤ d := by omega
  exact net_rate hd' hk (cost_nonneg (by omega) hr hr')
    (fun he hb hs hle => seed hd' he hb hs hle) (assisted hk hd hr hr')

theorem compression_bounds : (5255:ℝ)/10000 < LOCC 3 ∧ (10836:ℝ)/10000 < L :=
  of_transition transition

end E17.Merge
