module

public import LeanPlayground.E17.LiftDefs
public import LeanPlayground.E17.WeakRepeat

/-!
# Accumulating outputs of an assisted dimension reduction

The extra register holds previously collected dimension-`d` pairs. After
the last batch the target protocol runs if enough pairs are available.
-/

@[expose] public noncomputable section
namespace E17.Weak.Lift

open scoped ComplexOrder

variable {Ω : Type} [Fintype Ω] {d n a : ℕ} {p : Ω → ℝ} {y : Ω → ℕ}

private theorem Produces.reserve (h : Produces d n a p y) (hd : 2 ≤ d)
    (hs : ∑ w, p w = 1) (b m c : ℕ) {k : ℕ} {s : ℝ} (target : Score k (copies d m) s) :
    Score k (par (copies d c) (par (copies 2 (a*b)) (copies (d+1) (n*b))))
      (batchWin p y b (m-c) * s) := by
  induction b generalizing c with
  | zero =>
    rw [Nat.mul_zero, Nat.mul_zero, ← score_assoc]
    apply (score_unit_right (par (copies d c) trivialPair)).mpr
    apply (score_unit_right (copies d c)).mpr
    by_cases hm : m ≤ c
    · rw [Nat.sub_eq_zero_of_le hm, batchWin_zero y hs, one_mul]
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [Nat.add_comm, score_split]
      have hv := copies_state hd j
      have ht := target.discard _ hv.1.isHermitian
      rwa [hv.2, Complex.one_re, one_mul] at ht
    · rw [batchWin, ite_eq_right (mt Nat.sub_eq_zero_iff_le.mp hm), zero_mul]
      exact .giveUp _
  | succ b ih =>
    rw [show a*(b+1) = a+a*b by rw [Nat.mul_succ, Nat.add_comm],
      show n*(b+1) = n+n*b by rw [Nat.mul_succ, Nat.add_comm]]
    -- Expose the next batch and leave the reserve with the later batches.
    rw [score_move, score_split_left 2 a (a*b), score_interchange, ← score_assoc,
      score_split_right (d+1) n (n*b), score_interchange, score_assoc,
      score_interchange, score_assoc, batchWin, Finset.sum_mul]
    simp only [mul_assoc]
    apply h _ k (fun r => batchWin p y b (m-c-r) * s)
    intro r
    rw [← score_assoc, ← score_split_left, Nat.sub_sub, Nat.add_comm c r]
    exact ih (r+c)

/-- Repeating a dimension reduction and then running a protocol for
`m` outputs multiplies its score by the probability of meeting that quota. -/
theorem Produces.repeat_score (h : Produces d n a p y) (hd : 2 ≤ d) (hs : ∑ w, p w = 1)
    (b m : ℕ) {k : ℕ} {s : ℝ} (target : Score k (copies d m) s) :
    Score k (par (copies 2 (a*b)) (copies (d+1) (n*b))) (batchWin p y b m * s) :=
  (score_unit _).mp (h.reserve hd hs b m 0 target)

end E17.Weak.Lift
