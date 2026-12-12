module

public import LeanPlayground.A36.Matrix
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-! # Agreement with Mathlib's simple cycle graph for every length at least three -/

@[expose] public section

namespace A36

/-- At every time, from every starting site, some probability differs from `1/n`. -/
def NoMixing (n : ℕ) [NeZero n] : Prop :=
  ∀ (t : ℝ) (j : ZMod n), ∃ i : ZMod n, ‖transition n t i j‖ ^ 2 ≠ 1 / (n : ℝ)

/-- The two shifts in the spectral model are the two distinct neighbors of a vertex. -/
theorem adjacency_cycleGraph (m : ℕ) :
    (SimpleGraph.cycleGraph (m + 3)).adjMatrix ℂ = adjacency (m + 3) := by
  refine Matrix.ext fun i j => ?_
  change (if i - j = 1 ∨ j - i = 1 then (1 : ℂ) else 0) =
    (if j = i + 1 then 1 else 0) + (if j = i - 1 then 1 else 0)
  have hne : i + 1 ≠ i - 1 := by
    intro he
    have h2 : (1 + 1 : Fin (m + 3)) = 0 := by
      exact add_left_cancel (show i + (1 + 1) = i + 0 by
        rw [← add_assoc, he, sub_add_cancel, add_zero])
    have hv := congrArg Fin.val h2
    simp [Fin.val_add, Nat.mod_eq_of_lt (show 2 < m + 3 by omega)] at hv
  have hleft : i - j = 1 ↔ j = i - 1 := by
    rw [sub_eq_iff_eq_add', eq_sub_iff_add_eq, eq_comm]
  have hright : j - i = 1 ↔ j = i + 1 := sub_eq_iff_eq_add'
  by_cases hp : j = i + 1
  · simp [hp, hne]
  · simp [hleft, hright, hp]

/-- Transfer a non-mixing result to the conventional matrix on `Fin n`. -/
theorem NoMixing.cycleGraph {n : ℕ} [NeZero n] (h : NoMixing n) (hn : 3 ≤ n)
    (t : ℝ) (j : Fin n) :
    ∃ i : Fin n, ‖NormedSpace.exp
      (((t : ℂ) * Complex.I) • (SimpleGraph.cycleGraph n).adjMatrix ℂ) i j‖ ^ 2 ≠ 1 / (n : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [adjacency_cycleGraph]
  exact h t j

end A36
