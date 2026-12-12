module

public import LeanPlayground.E17.BoxAdaptive

/-!
# A fixed quota after the first round

Use the adaptive construction with the continuation that discards
surplus pairs and gives up on a shortage.
-/

@[expose] public noncomputable section
namespace E17.Box
open Weak
open scoped ComplexOrder

private theorem win_step (p : ℝ) (n m : ℕ) :
    win p (n + 1) m = p * win p n (m - 1) + (1 - p) * win p n m := by
  cases m with
  | zero => simp
  | succ m => rfl

private theorem average_quota (p s : ℝ) (n m j : ℕ) :
    average p (fun i => if m ≤ i then s else 0) n j = win p n (m - j) * s := by
  induction n generalizing j with
  | zero =>
    by_cases h : m ≤ j
    · simp [average, h, Nat.sub_eq_zero_of_le h]
    · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (show m - j ≠ 0 by omega)
      simp [average, h, hi]
  | succ n ih =>
    rw [average, ih, ih, win_step, Nat.sub_add_eq, add_mul, mul_assoc, mul_assoc]

/-- A product of local subset instruments attains the binomial conversion
score while satisfying the first-round column restriction. -/
theorem collect_front {d c n m k : ℕ} (hc : 2 ≤ c) (hd : c < d)
    {s : ℝ} (h : Score k (copies c m) s) :
    Front d c n k (win (((c : ℝ) - 1) / (d - 1)) n m * s) := by
  have hs (i : ℕ) : Score k (copies c i) (if m ≤ i then s else 0) := by
    by_cases hi : m ≤ i
    · rw [ite_eq_left hi]
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [Nat.add_comm, score_split]
      have hv := copies_state hc a
      have hu := h.discard _ hv.1.isHermitian
      rwa [hv.2, Complex.one_re, one_mul] at hu
    · rw [ite_eq_right hi]
      exact .giveUp _
  have h' := collect_adaptive (n := n) hc hd hs
  rwa [average_quota, Nat.sub_zero] at h'

end E17.Box
