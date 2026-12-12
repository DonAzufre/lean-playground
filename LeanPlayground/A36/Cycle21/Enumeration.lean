import LeanPlayground.A36.Cycle21.TruthTable

/-!
# Classifying the possible extreme-growth patterns for the 21-cycle

We turn the two finite filters into a propositional formula, prove it
expresses `survives`, and compare its truth table with that of the orbit.
No time sampling, floating-point arithmetic or external SAT result is used.
-/

namespace A36.Cycle21

open Mark Formula

private def someOf {α} (xs : List α) (p : α → Formula) : Formula :=
  xs.foldr (fun x acc => either (p x) acc) (neg yes)

private def allOf {α} (xs : List α) (p : α → Formula) : Formula :=
  xs.foldr (fun x acc => both (p x) acc) yes

private theorem eval_someOf {α} (xs : List α) (p : α → Formula) (s : Labels) :
    eval s (someOf xs p) = true ↔ ∃ x ∈ xs, eval s (p x) = true := by
  induction xs <;> simp_all [someOf, eval]

private theorem eval_allOf {α} (xs : List α) (p : α → Formula) (s : Labels) :
    eval s (allOf xs p) = true ↔ ∀ x ∈ xs, eval s (p x) = true := by
  induction xs <;> simp_all [allOf, eval]

private def atLeast {α} (p : α → Formula) : List α → Nat → Formula
  | _, 0 => yes
  | [], _ + 1 => neg yes
  | x :: xs, n + 1 => either (both (p x) (atLeast p xs n)) (atLeast p xs (n + 1))

private theorem eval_atLeast {α} (p : α → Formula) (xs : List α) (n : Nat) (s : Labels) :
    eval s (atLeast p xs n) = true ↔ n ≤ xs.countP (fun x => eval s (p x)) := by
  induction xs generalizing n with
  | nil => cases n <;> simp [atLeast, eval]
  | cons x xs ih =>
    cases n with
    | zero => simp [atLeast, eval]
    | succ n =>
      simp only [atLeast, eval, Bool.or_eq_true, Bool.and_eq_true, ih, List.countP_cons]
      cases eval s (p x) <;> simp <;> omega

private def shiftsOK (r : Nat) : Formula :=
  let hit := fun j => both (atom (fold j) low) (atom (fold (j + r)) high)
  let xs := List.range 21
  either (neg (atLeast hit xs 1)) (atLeast hit xs 2)

private theorem eval_shiftsOK (r : Nat) (s : Labels) :
    eval s (shiftsOK r) = true ↔ jumps s r ≠ 1 := by
  simp only [shiftsOK, eval, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    eval_atLeast, jumps, Bool.decide_and]
  omega

/-- Test both possibilities for the endpoint correction. -/
private def boundOK (d r k : Nat) (m : Mark) : Formula :=
  let xs := group d r
  let ok := fun t => neg (atLeast (fun i => atom i m) xs (t / (2 * d) + 1))
  both (ok k) (either (neg (someOf xs (fun i => atom i mid)))
    (if k = 0 then neg yes else ok (k - 1)))

private theorem eval_boundOK (d r k : Nat) (m : Mark) (s : Labels) (hd : 0 < d) :
    eval s (boundOK d r k m) = true ↔ bound s d r m ≤ k := by
  have hpos : 0 < 2 * d := by omega
  have aux (a b : Nat) : ¬ b / (2 * d) + 1 ≤ a ↔ 2 * d * a ≤ b := by
    rw [Nat.not_le, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hpos, Nat.mul_comm]
  simp only [boundOK, eval, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, eval_atLeast, aux, eval_someOf, decide_eq_true_eq, bound]
  split <;> split <;> rename_i hk hm <;>
    simp [eval, ← Bool.not_eq_true, eval_atLeast, aux, hm] <;> omega

private def tests : Formula :=
  both (someOf (List.finRange 11) (fun i => atom i low)) <|
  both (someOf (List.finRange 11) (fun i => atom i high)) <|
  both (allOf (List.range 10) (fun r => shiftsOK (r + 1))) <|
  someOf (List.range 43) fun k =>
    allOf [3, 7] fun d =>
      allOf (List.range d) fun r => both (boundOK d r k high) (boundOK d r (42 - k) low)

private theorem eval_tests (s : Labels) : eval s tests = true ↔ survives s := by
  simp [tests, survives, eval, eval_someOf, eval_allOf, eval_shiftsOK, eval_boundOK,
    List.mem_finRange]

private def same (v : Labels) : Formula :=
  allOf (List.finRange 11) (fun i => atom i (v i))

private def orbit : Formula :=
  someOf multipliers fun u =>
    either (same (reindex u representative)) (same (invert (reindex u representative)))

private theorem eval_orbit (s : Labels) : eval s orbit = true ↔ inOrbit s := by
  have hs (v : Labels) : eval s (same v) = true ↔ s = v := by
    simp [same, eval_allOf, eval, List.mem_finRange, funext_iff]
  simp only [orbit, inOrbit, eval_someOf, eval, Bool.or_eq_true, hs]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private theorem checked : table tests = table orbit := by decide +kernel

theorem classification (s : Labels) : survives s ↔ inOrbit s := by
  rw [← eval_tests, ← eval_orbit, of_table_eq checked s]

/-- A concrete, duplicate-free enumeration of all surviving labelings. -/
def candidates : List Labels :=
  multipliers.flatMap fun u =>
    [reindex u representative, invert (reindex u representative)]

theorem survivors_exactly_twelve :
    candidates.length = 12 ∧ candidates.Nodup ∧
      ∀ s : Labels, survives s ↔ s ∈ candidates := by
  refine ⟨by decide, ?_, ?_⟩
  · let f := fun (s : Labels) => (List.finRange 11).map s
    have h : (candidates.map f).Nodup := by decide +kernel
    exact (List.pairwise_map.mp h).imp (fun h e => h (congrArg f e))
  · intro s
    simp [classification, inOrbit, candidates]

end A36.Cycle21
