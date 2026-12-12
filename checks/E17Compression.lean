module

import LeanPlayground.E17.MergeImplication

open E17 E17.Estimate

/-- Conditional only. The inequality called Transition is not a Lean result. -/
example (transition : Transition) :
    (5255:ℝ)/10000 < LOCC 3 ∧ (10836:ℝ)/10000 < L :=
  of_transition transition

#print axioms E17.Estimate.entropy_upper
#print axioms E17.Estimate.of_transition
