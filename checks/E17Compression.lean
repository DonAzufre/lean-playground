module

import LeanPlayground.E17.MergeBounds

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
