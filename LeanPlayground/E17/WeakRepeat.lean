module

public import LeanPlayground.E17.BellBank
public import LeanPlayground.E17.BatchTrials

/-!
# Repeating an assisted conversion

Each batch spends a prescribed number of Bell pairs. The remaining
pairs and unprocessed four-dimensional inputs are untouched. Once the
bank suffices for the target, all unused registers may be discarded.
-/

@[expose] public noncomputable section
namespace E17.Weak

open Matrix
open scoped ComplexOrder

/-- A conversion can be followed by any protocol that uses the yield
together with an untouched auxiliary register. -/
def Assisted {Ω : Type} [Fintype Ω] (n a : ℕ) (p : Ω → ℝ) (y : Ω → ℕ) : Prop :=
  ∀ {H : Type} [Fintype H] [DecidableEq H] (T : Bi H) (k : ℕ) (f : ℕ → ℝ),
    (∀ m, Score k (par (copies 2 m) T) (f m)) →
    Score k (par (copies 2 a) (par (copies 4 n) T)) (∑ w, p w * f (y w))

/-- Group the pair of registers for the current batch together. -/
theorem score_interchange {H J K L : Type} [Fintype H] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq H] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    (R : Bi H) (S : Bi J) (T : Bi K) (U : Bi L) {k : ℕ} {s : ℝ} :
    Score k (par (par R S) (par T U)) s ↔ Score k (par (par R T) (par S U)) s := by
  apply score_relabel (Equiv.prodProdProdComm H J K L)
  ext x y
  rw [relabel_act]
  exact mul_mul_mul_comm _ _ _ _

variable {Ω : Type} [Fintype Ω] {n a : ℕ} {p : Ω → ℝ} {y : Ω → ℕ}

/-- The extra `c` pairs are already available beyond the planned costs. -/
theorem Assisted.repeat_bank (h : Assisted n a p y) (hs : ∑ w, p w = 1) (b k c : ℕ) :
    Score k (par (copies 2 (a*b+c)) (copies 4 (n*b))) (batchWin p y b (k-c) * (2:ℝ)^k) := by
  induction b generalizing c with
  | zero =>
    rw [Nat.mul_zero, Nat.mul_zero, Nat.zero_add, batchWin]
    apply (score_unit_right (copies 2 c)).mpr
    by_cases hk : k ≤ c
    · rw [ite_eq_left (Nat.sub_eq_zero_of_le hk), one_mul]
      exact bank_score hk
    · rw [ite_eq_right (mt Nat.sub_eq_zero_iff_le.mp hk), zero_mul]
      exact .giveUp _
  | succ b ih =>
    by_cases hk : k ≤ c
    · rw [Nat.sub_eq_zero_of_le hk, batchWin_zero y hs, one_mul, score_swap]
      have hv := copies_state (d := 4) (by decide) (n*(b+1))
      have ht := (bank_score (hk.trans (Nat.le_add_left c (a*(b+1))))).discard _ hv.1.isHermitian
      rwa [hv.2, Complex.one_re, one_mul] at ht
    rw [show a*(b+1)+c = a+(a*b+c) by rw [Nat.mul_succ, Nat.add_comm (a*b), Nat.add_assoc],
      show n*(b+1) = n+n*b by rw [Nat.mul_succ, Nat.add_comm],
      score_split_right 4 n (n*b), score_split_left 2 a (a*b+c),
      score_interchange, score_assoc, batchWin, Finset.sum_mul]
    simp only [mul_assoc]
    apply h _ k (fun m => batchWin p y b (k-c-m) * (2:ℝ)^k)
    intro m
    rw [← score_assoc, ← score_split_left, Nat.sub_sub,
      show m+(a*b+c) = a*b+(c+m) by omega]
    exact ih (c+m)

/-- The exact Bell score after reserving the full cost of all batches. -/
theorem Assisted.repeat_score (h : Assisted n a p y) (hs : ∑ w, p w = 1) (b k : ℕ) :
    Score k (par (copies 2 (a*b)) (copies 4 (n*b))) (batchWin p y b k * (2:ℝ)^k) := by
  simpa only [Nat.add_zero, Nat.sub_zero] using h.repeat_bank hs b k 0

end E17.Weak
