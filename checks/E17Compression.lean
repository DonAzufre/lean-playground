module

import LeanPlayground.E17.MergeEnvelope
import LeanPlayground.E17.MergeChainRate

open E17

/-- Independently expand the success probability and the entropy cost. -/
example (d k : ℕ) (hk : 2 ≤ k) (hd : k < d)
    (r : ℝ) (hr : 0 < r) (hr' : r < ((d:ℝ)-2)/(d-1)) :
    let p := ((k:ℝ)-1) / ((d:ℝ)-1)
    (Real.sqrt (p*(1-r)) + Real.sqrt ((1-p)*r))^2 * LOCC k -
      (r * Real.log (((d:ℝ)-2)/r) - (1-r) * Real.log (1-r)) / Real.log 2 ≤ LOCC d :=
  compression_transfer hk hd hr hr'

example : 0.5255045858 < LOCC 3 ∧ 1.0838687468 < L := merged_lower

#print axioms E17.Merge.signal_gram
#print axioms E17.Merge.trial
#print axioms E17.Merge.ideal
#print axioms E17.Merge.gram_code
#print axioms E17.Merge.typical
#print axioms E17.Merge.word_code
#print axioms E17.Merge.sketch_variance
#print axioms E17.Merge.decoder
#print axioms E17.Merge.robust
#print axioms E17.Merge.accurate
#print axioms E17.Merge.physical
#print axioms E17.Merge.compressed_block
#print axioms E17.Merge.seed
#print axioms E17.Merge.net_rate
#print axioms E17.Merge.transition
#print axioms E17.Merge.compression_bounds
#print axioms E17.compression_transfer
#print axioms E17.merged_lower
#print axioms E17.merged_lower_all
#print axioms E17.quantitative_gap

example {d : ℕ} {v : ℝ} (p : Estimate.Derives d v) :
    v ≤ LOCC d ∧ v ≤ 1 / (0.897981656 * ((d:ℝ)-1) + 0.102018344) := by
  rw [LOCC_eq p.dim]
  exact ⟨p.sound Merge.transition, p.ceiling⟩

example : 1.0838687468 < sSup Estimate.chainScores ∧
    sSup Estimate.chainScores < 1.113608495 ∧ sSup Estimate.chainScores ≤ L := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Estimate.chain_bounds
  exact ⟨h₁,h₂.trans_lt h₃,h₄⟩

#print axioms E17.Estimate.Derives.sound
#print axioms E17.Estimate.chain_lower
#print axioms E17.Merge.weighted_upper
#print axioms E17.Estimate.profile_step
#print axioms E17.Estimate.Derives.ceiling
#print axioms E17.Estimate.chain_bounds
#print axioms E17.merged_envelope
#print axioms E17.merged_envelope_stronger
#print axioms E17.merged_scaled
