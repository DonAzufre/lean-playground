module

public import LeanPlayground.E17.BellBank
public import LeanPlayground.E17.MergeLetters
public import LeanPlayground.E17.MergeTrial

/-!
# Collecting successful coherent filters

For a fixed string of public labels, the ideal input separates into a
product of single-copy filters. The continuation keeps a register of
successful pairs and discards any extra successes once its quota is full.
-/

@[expose] public noncomputable section
namespace E17.Merge
open Weak
open scoped ComplexOrder

variable {d k l m n : ℕ} {s : ℝ} {H : Type} [Fintype H] [DecidableEq H]

private def branch (k : ℕ) (r : ℝ) (τ : Fin n → Labels d) : Bi (word d n) :=
  filtered (copies d n) (fun xy =>
    ∏ i, signal d k r (letters xy.1 i) (letters xy.2 i) (τ i))

private theorem branch_zero (k : ℕ) (r : ℝ) (τ : Fin 0 → Labels d) :
    branch k r τ = trivialPair := by
  ext x y
  simp [branch, filtered, copies_zero]

private theorem branch_succ (k : ℕ) (r : ℝ) (τ : Fin (n + 1) → Labels d) :
    branch k r τ = par (filtered (rho d) (fun xy => signal d k r xy.1 xy.2 (τ 0)))
      (branch k r (τ ∘ Fin.succ)) := by
  ext x y
  simp only [branch, filtered, Matrix.of_apply, Fin.prod_univ_succ, copies_succ, par,
    Function.comp_apply, letters, Fin.cases_zero, Fin.cases_succ, Complex.ofReal_mul]
  erw [Matrix.of_apply, Matrix.of_apply]
  ring

private theorem next_success (hk : 2 ≤ k) (T : Bi H)
    (h : Score l (par (copies k m) T) s) :
    Score l (par (copies k (m - 1)) (par (rho k) T)) s := by
  cases m with
  | zero =>
    have h' := ((score_unit T).mp h).discard _ (rho_psd hk).isHermitian
    rw [trace_rho hk, Complex.one_re, one_mul] at h'
    exact (score_unit _).mpr h'
  | succ m =>
    exact (score_move _ _ _).mp ((score_assoc (rho k) (copies k m) T).mp h)

private theorem win_step (p : ℝ) (n m : ℕ) :
    win p (n + 1) m = p * win p n (m - 1) + (1 - p) * win p n m := by
  cases m with
  | zero => simp
  | succ m => rfl

private theorem ideal_aux (hk : 2 ≤ k) (hd : k < d) {r : ℝ}
    (hr : 0 < r) (hr' : r < ((d : ℝ) - 2) / (d - 1))
    (T : Bi H) (h : Score l (par (copies k m) T) s) (τ : Fin n → Labels d) :
    Score l (par (branch k r τ) T) ((Fintype.card (Labels d) : ℝ)⁻¹ ^ n *
      (win (Estimate.keepProb d k r) n m * s)) := by
  induction n generalizing H m with
  | zero =>
    rw [branch_zero, pow_zero, one_mul]
    cases m with
    | zero => rw [win_zero, one_mul]; exact h
    | succ m => rw [win_zero_succ, zero_mul]; exact .giveUp _
  | succ n ih =>
    rw [branch_succ]
    apply (score_assoc _ _ _).mpr
    have yes := ih (par (rho k) T) (next_success hk T h) (τ ∘ Fin.succ)
    have no := ih T h (τ ∘ Fin.succ)
    convert trial hk hd hr hr' (τ 0) ((score_move _ _ _).mp yes) no using 1
    rw [win_step, pow_succ]
    ring

/-- Score of one ideal label string. The factor in front of the binomial
tail is the probability of this string before projection. -/
theorem ideal {d k : ℕ} (hk : 2 ≤ k) (hd : k < d) {r : ℝ}
    (hr : 0 < r) (hr' : r < ((d : ℝ) - 2) / (d - 1))
    {n m l : ℕ} {s : ℝ} (h : Score l (copies k m) s) (τ : Fin n → Labels d) :
    Score l (filtered (copies d n) (fun xy =>
      ∏ i, signal d k r (letters xy.1 i) (letters xy.2 i) (τ i)))
      ((Fintype.card (Labels d) : ℝ)⁻¹ ^ n * (win (Estimate.keepProb d k r) n m * s)) :=
  (score_unit_right _).mp
    (ideal_aux hk hd hr hr' trivialPair ((score_unit_right _).mpr h) τ)

end E17.Merge
