module

public import LeanPlayground.E17.Results

/-!
# Concentration for batches with a finite set of possible yields

The recursion tracks the remaining target, truncated at zero. A shifted
second moment bounds the failure probability without an assumption on the
maximum yield or the number of possible outcomes.
-/

@[expose] public noncomputable section
namespace E17.Weak

open Filter

variable {Ω : Type} [Fintype Ω]

/-- Probability of producing at least `m` units in `b` independent batches. -/
def batchWin (p : Ω → ℝ) (y : Ω → ℕ) : ℕ → ℕ → ℝ
  | 0, m => if m = 0 then 1 else 0
  | b + 1, m => ∑ w, p w * batchWin p y b (m - y w)

variable {p : Ω → ℝ} (y : Ω → ℕ)

theorem batchWin_zero (hs : ∑ w, p w = 1) (b : ℕ) : batchWin p y b 0 = 1 := by
  induction b with
  | zero => rfl
  | succ b ih => simp [batchWin, ih, hs]

theorem batchWin_bounds (hp : ∀ w, 0 ≤ p w) (hs : ∑ w, p w = 1) (b m : ℕ) :
    0 ≤ batchWin p y b m ∧ batchWin p y b m ≤ 1 := by
  induction b generalizing m with
  | zero => simp only [batchWin]; split <;> simp
  | succ b ih =>
    rw [batchWin]
    constructor
    · exact Finset.sum_nonneg fun w _ => mul_nonneg (hp w) (ih _).1
    · apply le_trans _ hs.le
      exact Finset.sum_le_sum fun w _ => mul_le_of_le_one_right (hp w) (ih _).2

private def mean (p : Ω → ℝ) (y : Ω → ℕ) : ℝ := ∑ w, p w * (y w : ℝ)

private def variance (p : Ω → ℝ) (y : Ω → ℕ) : ℝ :=
  ∑ w, p w * ((y w : ℝ) - mean p y) ^ 2

private theorem moment_step (hs : ∑ w, p w = 1) (b : ℕ) (a : ℝ) :
    (∑ w, p w * ((b * mean p y - (a - y w)) ^ 2 + b * variance p y)) =
      (((b + 1 : ℕ) : ℝ) * mean p y - a) ^ 2 + ((b + 1 : ℕ) : ℝ) * variance p y := by
  let z := ((b + 1 : ℕ) : ℝ) * mean p y - a
  have h₀ : ∑ w, p w * ((y w : ℝ) - mean p y) = 0 := by
    rw [show (∑ w, p w * ((y w : ℝ) - mean p y)) =
      (∑ w, p w * (y w : ℝ)) - ∑ w, p w * mean p y by
        simp only [mul_sub, Finset.sum_sub_distrib], ← Finset.sum_mul, hs, one_mul]
    exact sub_self _
  calc
    _ = ∑ w, (p w * (z ^ 2 + b * variance p y) +
        2 * z * (p w * ((y w : ℝ) - mean p y)) + p w * ((y w : ℝ) - mean p y) ^ 2) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      unfold z
      push_cast
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hs,
        ← Finset.mul_sum, h₀]
      change 1 * (z ^ 2 + b * variance p y) + 2 * z * 0 + variance p y =
        z ^ 2 + ((b + 1 : ℕ) : ℝ) * variance p y
      push_cast
      ring

/-- On a branch already meeting the target, the failure contribution is
zero. Otherwise shifting the center and the target preserves their gap. -/
private theorem batch_moment (hp : ∀ w, 0 ≤ p w) (hs : ∑ w, p w = 1)
    (b m : ℕ) (a : ℝ) (ha : m ≤ a) :
    (1 - batchWin p y b m) * (a - m) ^ 2 ≤
      (b * mean p y - a) ^ 2 + b * variance p y := by
  have hv : 0 ≤ variance p y := Finset.sum_nonneg fun w _ => mul_nonneg (hp w) (sq_nonneg _)
  induction b generalizing m a with
  | zero =>
    rw [batchWin, Nat.cast_zero, zero_mul, zero_mul, zero_sub, neg_sq, add_zero]
    split
    · rw [sub_self, zero_mul]
      exact sq_nonneg _
    · rw [sub_zero, one_mul]
      exact pow_le_pow_left₀ (sub_nonneg.mpr ha) (sub_le_self _ (by positivity)) _
  | succ b ih =>
    rw [batchWin, ← moment_step y hs b a, ← hs, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← mul_one_sub, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hp w)
    by_cases h : y w ≤ m
    · have h₁ : ((m - y w : ℕ) : ℝ) ≤ a - y w := by
        rw [Nat.cast_sub h]
        exact sub_le_sub_right ha _
      have h₂ := ih (m - y w) (a - y w) h₁
      rw [Nat.cast_sub h, sub_sub_sub_cancel_right] at h₂
      exact h₂
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), batchWin_zero y hs, sub_self, zero_mul]
      positivity

/-- Any positive yield below the expected yield per batch can be
achieved with arbitrarily small failure probability. -/
theorem batchWin_eventually (hp : ∀ w, 0 ≤ p w) (hs : ∑ w, p w = 1)
    {q : ℝ} (hq : 0 < q) (hlt : q < ∑ w, p w * (y w : ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, 1 - ε ≤ batchWin p y b ⌊q * b⌋₊ := by
  have hg : 0 < mean p y - q := sub_pos.mpr hlt
  have hden : 0 < ε * (mean p y - q) ^ 2 := by positivity
  have ht : Tendsto (fun b : ℕ => (b : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_ge_atTop (variance p y / (ε * (mean p y - q) ^ 2)))]
    with b hb hh
  let m := ⌊q * b⌋₊
  have hm : (m : ℝ) ≤ q * b := Nat.floor_le (by positivity)
  have hd : b * (mean p y - q) ≤ b * mean p y - m := by linarith only [hm]
  have hpos : 0 < b * (mean p y - q) := mul_pos hb hg
  have hmass := batch_moment y hp hs b m (b * mean p y) (by linarith only [hd, hpos])
  rw [sub_self, zero_pow (by decide : 2 ≠ 0), zero_add] at hmass
  have hu := (batchWin_bounds y hp hs b m).2
  have hc : (1 - batchWin p y b m) * (b * (mean p y - q)) ^ 2 ≤
      ε * (b * (mean p y - q)) ^ 2 := by
    calc
      _ ≤ (1 - batchWin p y b m) * (b * mean p y - m) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le hd _) (sub_nonneg.mpr hu)
      _ ≤ b * variance p y := hmass
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hden).mp hh) hb.le
        linarith only [h]
  have he := le_of_mul_le_mul_right hc (pow_pos hpos 2)
  change 1 - ε ≤ batchWin p y b m
  linarith only [he]

end E17.Weak
