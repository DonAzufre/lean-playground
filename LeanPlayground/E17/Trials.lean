module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Success counts for independent trials

The recursion conditions on the first trial. A quadratic estimate with
an arbitrary center gives a lower tail bound without a probability space.
Thus every target rate strictly below the success probability can be
met with vanishing error.
-/

@[expose] public noncomputable section

namespace E17

open Filter

/-- Probability of at least `m` successes in `n` independent Bernoulli
trials with success probability `p`. The arguments are `p n m`. -/
def win (p : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, m + 1 => p * win p n m + (1-p) * win p n (m+1)

@[simp] theorem win_zero (p : ℝ) (n : ℕ) : win p n 0 = 1 := by
  cases n <;> rfl

@[simp] theorem win_zero_succ (p : ℝ) (m : ℕ) : win p 0 (m+1) = 0 := rfl

theorem win_succ_succ (p : ℝ) (n m : ℕ) :
    win p (n+1) (m+1) = p * win p n m + (1-p) * win p n (m+1) := rfl

theorem win_bounds {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n m : ℕ) :
    0 ≤ win p n m ∧ win p n m ≤ 1 := by
  have hb : 0 ≤ 1-p := sub_nonneg.mpr hp'
  induction n generalizing m with
  | zero => cases m <;> simp
  | succ n ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [win_succ_succ]
      refine ⟨add_nonneg (mul_nonneg hp (ih m).1) (mul_nonneg hb (ih (m+1)).1), ?_⟩
      have h := add_le_add (mul_le_mul_of_nonneg_left (ih m).2 hp)
        (mul_le_mul_of_nonneg_left (ih (m+1)).2 hb)
      simpa using h

/-- The second moment about `a` controls the failure probability. In
the success branch the center and the target both shift by one. -/
theorem win_moment {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (n m : ℕ) (a : ℝ) (ha : m ≤ a) :
    (1 - win p n m) * (a-m)^2 ≤ (n*p-a)^2 + n*p*(1-p) := by
  have hb : 0 ≤ 1-p := sub_nonneg.mpr hp'
  induction n generalizing m a with
  | zero =>
    cases m with
    | zero => simp [sq_nonneg]
    | succ m =>
      simp only [win_zero_succ, sub_zero, one_mul, Nat.cast_zero, zero_mul, zero_sub,
        neg_sq, add_zero]
      exact pow_le_pow_left₀ (sub_nonneg.mpr ha) (sub_le_self _ (by positivity)) _
  | succ n ih =>
    cases m with
    | zero =>
      rw [win_zero, sub_self, zero_mul]
      positivity
    | succ m =>
      rw [win_succ_succ]
      push_cast at ha ⊢
      have h := add_le_add (mul_le_mul_of_nonneg_left (ih m (a-1) (by linarith)) hp)
        (mul_le_mul_of_nonneg_left (ih (m+1) a (by push_cast; exact ha)) hb)
      push_cast at h
      linarith only [h]

/-- A rate below `p` is attainable with arbitrarily small error for
all sufficiently large blocks. -/
theorem win_eventually {p q ε : ℝ} (hq : 0 ≤ q) (hqp : q < p)
    (hp : p ≤ 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 1 - ε ≤ win p n ⌊q * n⌋₊ := by
  have hp₀ := hq.trans hqp.le
  have hgap := sub_pos.mpr hqp
  have hh : 0 < ε * (p-q)^2 := by positivity
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_ge_atTop (p*(1-p)/(ε*(p-q)^2)))] with n hn h
  let m := ⌊q * n⌋₊
  have hm : (m : ℝ) ≤ q * n := Nat.floor_le (by positivity)
  have hdist : n*(p-q) ≤ n*p-m := by linarith
  have hpos : 0 < (n:ℝ)*(p-q) := mul_pos hn hgap
  have hm' := win_moment hp₀ hp n m (n*p) (by linarith)
  rw [sub_self, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add] at hm'
  have hu := (win_bounds hp₀ hp n m).2
  have hc : (1 - win p n m) * (n*(p-q))^2 ≤ ε * (n*(p-q))^2 := by
    calc
      _ ≤ (1 - win p n m) * (n*p-m)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hpos.le hdist _) (sub_nonneg.mpr hu)
      _ ≤ n*p*(1-p) := hm'
      _ ≤ ε * (n*(p-q))^2 := by
        have he := mul_le_mul_of_nonneg_left ((div_le_iff₀ hh).mp h) hn.le
        linarith only [he]
  have he := le_of_mul_le_mul_right hc (pow_pos hpos 2)
  change 1 - ε ≤ win p n m
  linarith only [he]

end E17
