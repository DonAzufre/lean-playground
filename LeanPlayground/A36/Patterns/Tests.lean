module

public import LeanPlayground.A36.Patterns.TruthTable

/-!
# Classifying the possible extreme-growth patterns for cycles

We turn the two finite filters into a propositional formula, prove it
expresses `survives`, and compute its truth table.
No time sampling, floating-point arithmetic or external SAT result is used.
-/

@[expose] public section

namespace A36.Patterns

open Mark Formula

variable {n : Nat}

def someOf {α} (xs : List α) (p : α → Formula n) : Formula n :=
  xs.foldr (fun x acc => either (p x) acc) (neg yes)

def allOf {α} (xs : List α) (p : α → Formula n) : Formula n :=
  xs.foldr (fun x acc => both (p x) acc) yes

theorem eval_someOf {α} (xs : List α) (p : α → Formula n) (s : Labels n) :
    eval s (someOf xs p) = true ↔ ∃ x ∈ xs, eval s (p x) = true := by
  induction xs <;> simp_all [someOf, eval]

theorem eval_allOf {α} (xs : List α) (p : α → Formula n) (s : Labels n) :
    eval s (allOf xs p) = true ↔ ∀ x ∈ xs, eval s (p x) = true := by
  induction xs <;> simp_all [allOf, eval]

def atLeast {α} (p : α → Formula n) : List α → Nat → Formula n
  | _, 0 => yes
  | [], _ + 1 => neg yes
  | x :: xs, n + 1 => either (both (p x) (atLeast p xs n)) (atLeast p xs (n + 1))

private theorem eval_atLeast {α} (p : α → Formula n) (xs : List α) (k : Nat) (s : Labels n) :
    eval s (atLeast p xs k) = true ↔ k ≤ xs.countP (fun x => eval s (p x)) := by
  induction xs generalizing k with
  | nil => cases k <;> simp [atLeast, eval]
  | cons x xs ih =>
    cases k with
    | zero => simp [atLeast, eval]
    | succ k =>
      simp only [atLeast, eval, Bool.or_eq_true, Bool.and_eq_true, ih, List.countP_cons]
      cases eval s (p x) <;> simp <;> omega

def shiftsOK (r : Nat) : Formula n :=
  let hit := fun j => both (atom (fold n j) low) (atom (fold n (j + r)) high)
  let xs := List.range n
  either (neg (atLeast hit xs 1)) (atLeast hit xs 2)

private theorem eval_shiftsOK (r : Nat) (s : Labels n) :
    eval s (shiftsOK r) = true ↔ jumps s r ≠ 1 := by
  simp only [shiftsOK, eval, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    eval_atLeast, jumps, Bool.decide_and]
  omega

/-- Test both possibilities for the endpoint correction. -/
def boundOK (d r k : Nat) (m : Mark) : Formula n :=
  let xs := group n d r
  let ok := fun t => neg (atLeast (fun i => atom i m) xs (t / (2 * d) + 1))
  both (ok k) (either (neg (someOf xs (fun i => atom i mid)))
    (if k = 0 then neg yes else ok (k - 1)))

private theorem eval_boundOK (d r k : Nat) (m : Mark) (s : Labels n) (hd : 0 < d) :
    eval s (boundOK d r k m) = true ↔ bound s d r m ≤ k := by
  have hpos : 0 < 2 * d := by omega
  have aux (a b : Nat) : ¬ b / (2 * d) + 1 ≤ a ↔ 2 * d * a ≤ b := by
    rw [Nat.not_le, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hpos, Nat.mul_comm]
  simp only [boundOK, eval, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, eval_atLeast, aux, eval_someOf, decide_eq_true_eq, bound]
  split <;> split <;> rename_i hk hm <;>
    simp [eval, ← Bool.not_eq_true, eval_atLeast, aux, hm] <;> omega

def tests (n : Nat) (D : List Nat) : Formula n :=
  both (someOf (List.finRange (n / 2 + 1)) (fun i => atom i low)) <|
  both (someOf (List.finRange (n / 2 + 1)) (fun i => atom i high)) <|
  both (allOf (List.range (n / 2)) (fun r => shiftsOK (r + 1))) <|
  someOf (List.range (2 * n + 1)) fun k =>
    allOf D fun d =>
      allOf (List.range d) fun r => both (boundOK d r k high) (boundOK d r (2 * n - k) low)

theorem eval_tests (D : List Nat) (hD : ∀ d ∈ D, 0 < d) (s : Labels n) : eval s (tests n D) = true ↔ survives D s := by
  simp only [tests, survives, eval, Bool.and_eq_true, eval_someOf, eval_allOf, eval_shiftsOK,
    List.mem_finRange, true_and, decide_eq_true_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine exists_congr fun k => and_congr_right fun _ => ?_
  refine forall_congr' fun d => forall_congr' fun hd => ?_
  refine forall_congr' fun r => forall_congr' fun _ => ?_
  rw [eval_boundOK d r k high s (hD d hd), eval_boundOK d r (2 * n - k) low s (hD d hd)]

end A36.Patterns
