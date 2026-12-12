module

public import LeanPlayground.A36.Tangent.Bound
public import LeanPlayground.A36.Tangent.Derivation

/-! # An upper bound on algebraically independent phases at an exact mixing time -/

@[expose] public section

namespace A36.Tangent

/-- On an odd cycle, fewer than one quarter of all phases can be
algebraically independent at an exact mixing time. The bound also
applies when some neighboring phases coincide up to sign. -/
theorem rank_bound {n : ℕ} [NeZero n] (hn : Odd n) (hs : 1 < n)
    (t : ℝ) (hu : Uniform (phase (n := n) t)) {ι : Type} [Fintype ι]
    (s : ι → ZMod n) (h : AlgebraicIndependent ℚ (fun j => phase t (s j))) :
    4 * Fintype.card ι < n := by
  classical
  choose D hD using fun i : ι =>
    prescribe h (fun j => if i = j then phase t (s j) else 0)
  refine dimension_bound hn hs t hu s D fun i j => ?_
  rw [velocity, hD]
  split
  · exact div_self (phase_ne_zero _ _)
  · exact zero_div _

end A36.Tangent
