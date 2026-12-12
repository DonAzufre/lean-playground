module

public import LeanPlayground.A36.Patterns.Labels

/-!
# Parallel truth tables for reflection-symmetric labels

A natural number stores a table of `3^(n/2+1)` bits. The kernel can evaluate
bitwise operations on such numbers directly. Each bit corresponds to one
assignment of the independent labels. The proof of `of_table_eq` below ensures
that checking a single equality of naturals checks *every* assignment.
-/

@[expose] public section

namespace A36.Patterns

inductive Formula (n : Nat) where
  | atom (i : Fin (n / 2 + 1)) (m : Mark)
  | yes
  | both (p q : Formula n)
  | either (p q : Formula n)
  | neg (p : Formula n)

namespace Formula

variable {n : Nat}

def eval (s : Labels n) : Formula n → Bool
  | atom i m => decide (s i = m)
  | yes => true
  | both p q => eval s p && eval s q
  | either p q => eval s p || eval s q
  | neg p => !(eval s p)

/-- Three successive blocks, one for each possible value at the new index. -/
def join (n a b c : Nat) : Nat :=
  a ||| (b <<< n) ||| (c <<< (n + n))

private theorem join_bits (n a b c i : Nat)
    (ha : ∀ j ≥ n, a.testBit j = false)
    (hb : ∀ j ≥ n, b.testBit j = false)
    (hc : ∀ j ≥ n, c.testBit j = false) :
    (join n a b c).testBit i =
    if i < n then a.testBit i
    else if i < n + n then b.testBit (i - n)
    else if i < n + n + n then c.testBit (i - (n + n))
    else false := by
  simp only [join, Nat.testBit_or, Nat.testBit_shiftLeft]
  split
  · simp [show ¬ i ≥ n by omega, show ¬ i ≥ n + n by omega]
  rw [ha i (by omega)]
  split
  · simp [show i ≥ n by omega, show ¬ i ≥ n + n by omega]
  rw [hb (i - n) (by omega)]
  split
  · simp [show i ≥ n + n by omega]
  · simp [hc (i - (n + n)) (by omega)]

def block (n : Nat) (m v : Mark) : Nat :=
  if m = v then 2 ^ n - 1 else 0

/-- Atomic test on a partial list of indices. Adding a new index triples
the truth table, repeating old columns and interleaving a new one. -/
def column : List (Fin (n / 2 + 1)) → Fin (n / 2 + 1) → Mark → Nat
  | [], _, _ => 0
  | x :: xs, i, m =>
    let n := 3 ^ xs.length
    if i = x then join n (block n m .low) (block n m .mid) (block n m .high)
    else
      let v := column xs i m
      join n v v v

private theorem block_bound (n : Nat) (m v : Mark) (j : Nat) (h : j ≥ n) :
    (block n m v).testBit j = false := by
  unfold block
  split <;> simp [Nat.testBit_two_pow_sub_one, Nat.not_lt_of_ge h]

private theorem column_bound (xs : List (Fin (n / 2 + 1))) (i : Fin (n / 2 + 1)) (m : Mark)
    (j : Nat) (h : j ≥ 3 ^ xs.length) : (column xs i m).testBit j = false := by
  induction xs generalizing j with
  | nil => simp [column]
  | cons x xs ih =>
    rw [List.length_cons, Nat.pow_succ] at h
    simp only [column]
    split
    · rw [join_bits _ _ _ _ _ (block_bound _ _ _) (block_bound _ _ _) (block_bound _ _ _)]
      repeat' first | rfl | omega | split
    · rw [join_bits _ _ _ _ _ ih ih ih]
      repeat' first | rfl | omega | split

private theorem block_bit (n i : Nat) (h : i < n) (m v : Mark) :
    (block n m v).testBit i = decide (v = m) := by
  unfold block
  split <;> simp_all [Nat.testBit_two_pow_sub_one, eq_comm]

private def offset (n : Nat) : Mark → Nat
  | .low => 0
  | .mid => n
  | .high => n + n

private theorem join_bit (n a b c j : Nat) (m : Mark) (hj : j < n)
    (ha : ∀ i ≥ n, a.testBit i = false)
    (hb : ∀ i ≥ n, b.testBit i = false)
    (hc : ∀ i ≥ n, c.testBit i = false) :
    (join n a b c).testBit (j + offset n m) =
      (match m with
       | .low => a
       | .mid => b
       | .high => c).testBit j := by
  rw [join_bits _ _ _ _ _ ha hb hc]
  cases m <;> simp only [offset, Nat.add_zero, Nat.add_sub_cancel]
  · exact ite_eq_left hj
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

private theorem row (xs : List (Fin (n / 2 + 1))) (s : Labels n) :
    ∃ j < 3 ^ xs.length, ∀ i ∈ xs, ∀ m, (column xs i m).testBit j = decide (s i = m) := by
  induction xs with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨j, hj, hj'⟩ := ih
    refine ⟨j + offset (3 ^ xs.length) (s x), ?_, ?_⟩
    · rw [List.length_cons, Nat.pow_succ]
      cases s x <;> simp only [offset] <;> omega
    intro i hi m
    simp only [column]
    split
    · rename_i h
      subst i
      rw [join_bit _ _ _ _ _ _ hj (block_bound _ _ _) (block_bound _ _ _) (block_bound _ _ _)]
      cases s x <;> exact block_bit _ _ hj _ _
    · rename_i h
      have hit := hj' i ((List.mem_cons.mp hi).resolve_left h) m
      have hb := column_bound xs i m
      rw [join_bit _ _ _ _ _ _ hj hb hb hb]
      cases s x <;> exact hit

def table : Formula n → Nat
  | atom i m => column (List.finRange (n / 2 + 1)) i m
  | yes => 2 ^ (3 ^ (n / 2 + 1)) - 1
  | both p q => table p &&& table q
  | either p q => table p ||| table q
  | neg p => (2 ^ (3 ^ (n / 2 + 1)) - 1) ^^^ table p

theorem of_table_eq {p q : Formula n} (h : table p = table q) (s : Labels n) :
    eval s p = eval s q := by
  obtain ⟨j, hj, hcol⟩ := row (List.finRange (n / 2 + 1)) s
  rw [List.length_finRange] at hj
  have spec (f : Formula n) : (table f).testBit j = eval s f := by
    induction f with
    | atom i m => exact hcol i (List.mem_finRange i) m
    | yes => rw [table, Nat.testBit_two_pow_sub_one, decide_eq_true hj, eval]
    | neg p ih =>
      rw [table, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hj, ih, eval]
      exact Bool.true_bne _
    | _ => simp_all only [table, eval, Nat.testBit_or, Nat.testBit_and]
  rw [← spec p, h, spec q]

end Formula
end A36.Patterns
