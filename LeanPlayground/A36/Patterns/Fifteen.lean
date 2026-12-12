module

public import LeanPlayground.A36.Patterns.Tests

/-! # No labeling survives on fifteen vertices -/

@[expose] public section

namespace A36.Patterns

open Formula

set_option maxRecDepth 8000 in
private theorem empty_table : table (tests 15 [3, 5]) = table (neg (yes (n := 15))) := by
  decide +kernel

theorem no_survivor_fifteen (s : Labels 15) : ¬ survives [3, 5] s := by
  rw [← eval_tests [3, 5] (by decide), of_table_eq empty_table]
  simp [eval]

end A36.Patterns
