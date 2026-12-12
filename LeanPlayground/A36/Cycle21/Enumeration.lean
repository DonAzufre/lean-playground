module

public import LeanPlayground.A36.Patterns.Tests

/-! # The orbit of the remaining twelve labelings on the 21-cycle -/

@[expose] public section

namespace A36.Cycle21

open Patterns Patterns.Mark Patterns.Formula

def representative : Labels 21 := fun i =>
  [low, low, mid, high, low, high, high, high, high, mid, high][i.val]'i.isLt

def reindex (u : Nat) (s : Labels 21) : Labels 21 := fun i => s (fold 21 (u * i.val))

def invert (s : Labels 21) : Labels 21 := fun i =>
  match s i with
  | low => high
  | mid => mid
  | high => low

/-- Representatives of the units modulo 21 up to sign. -/
def multipliers : List Nat := [1, 2, 4, 5, 8, 10]

def inOrbit (s : Labels 21) : Prop :=
  ∃ u ∈ multipliers, s = reindex u representative ∨ s = invert (reindex u representative)

private def same (v : Labels 21) : Formula 21 :=
  allOf (List.finRange 11) (fun i => atom i (v i))

private def orbit : Formula 21 :=
  someOf multipliers fun u =>
    either (same (reindex u representative)) (same (invert (reindex u representative)))

private theorem eval_orbit (s : Labels 21) : eval s orbit = true ↔ inOrbit s := by
  have hs (v : Labels 21) : eval s (same v) = true ↔ s = v := by
    simp [same, eval_allOf, eval, List.mem_finRange, funext_iff]
  simp only [orbit, inOrbit, eval_someOf, eval, Bool.or_eq_true, hs]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private theorem checked : table (tests 21 [3, 7]) = table orbit := by decide +kernel

theorem classification (s : Labels 21) : survives [3, 7] s ↔ inOrbit s := by
  rw [← eval_tests [3, 7] (by decide), ← eval_orbit, of_table_eq checked s]

/-- A concrete, duplicate-free enumeration of all surviving labelings. -/
def candidates : List (Labels 21) :=
  multipliers.flatMap fun u =>
    [reindex u representative, invert (reindex u representative)]

theorem survivors_exactly_twelve :
    candidates.length = 12 ∧ candidates.Nodup ∧
      ∀ s : Labels 21, survives [3, 7] s ↔ s ∈ candidates := by
  refine ⟨by decide, ?_, ?_⟩
  · let f := fun (s : Labels 21) => (List.finRange 11).map s
    have h : (candidates.map f).Nodup := by decide +kernel
    exact (List.pairwise_map.mp h).imp (fun h e => h (congrArg f e))
  · intro s
    simp [classification, inOrbit, candidates]

end A36.Cycle21
