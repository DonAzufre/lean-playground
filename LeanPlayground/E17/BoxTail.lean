module

public import LeanPlayground.E17.BoxBinaryOpt

/-!
# Exponential decay of the binary first-round optimum

Bound the truncated reward by an exponential in the number of retained
pairs. If the target rate exceeds the retention probability, a base
strictly between one and two yields a strictly negative exponent.
-/

@[expose] public noncomputable section
namespace E17.Box

private theorem average_exp_bound {p b : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hb : 1 < b) (hb' : b ≤ 2) (n j k : ℕ) :
    average p (fun i => (2 : ℝ) ^ min i k) n j ≤
      (2 / b) ^ k * b ^ j * (1 + p * (b - 1)) ^ n := by
  have hb₀ : 0 < b := zero_lt_one.trans hb
  induction n generalizing j with
  | zero =>
    rw [average, pow_zero, mul_one]
    have ht := (one_le_div hb₀).mpr hb'
    calc
      _ = (2 / b) ^ min j k * b ^ min j k := by
        rw [← mul_pow, div_mul_cancel₀ _ hb₀.ne']
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ ht (min_le_right j k))
        (pow_le_pow_right₀ hb.le (min_le_left j k)) (by positivity) (by positivity)
  | succ n ih =>
    rw [average]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (ih (j + 1)) hp)
      (mul_le_mul_of_nonneg_left (ih j) (sub_nonneg.mpr hp'))) (le_of_eq ?_)
    rw [pow_succ, pow_succ]
    ring

private theorem negative_exponent {p r b : ℝ} (hp : 0 < p) (hr : p < r)
    (hb : 1 < b) (hbr : b < r / p) :
    Real.log (1 + p * (b - 1)) - r * Real.log b < 0 := by
  have hb₀ : 0 < b := zero_lt_one.trans hb
  have hx := sub_pos.mpr hb
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hb₀)
  rw [Real.log_inv] at hlog
  apply sub_neg.mpr
  calc
    _ ≤ p * (b - 1) := by
      simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + p * (b - 1))
    _ < r * (1 - b⁻¹) := by
      have ht := (lt_div_iff₀ hp).mp hbr
      field_simp
      linarith only [ht]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hlog]) (hp.trans hr).le

/-- Above the binary retention rate the optimal Bell pass probability
is bounded by a fixed geometric sequence, uniformly in the target size. -/
theorem binary_decay {d : ℕ} (hd : 2 < d) {r : ℝ} (hr : 1 / ((d : ℝ) - 1) < r) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ n k : ℕ, r * n ≤ (k : ℝ) →
      binaryValue d n k ≤ a ^ n * (2 : ℝ) ^ k := by
  let p := 1 / ((d : ℝ) - 1)
  have hd' : 2 < (d : ℝ) := by exact_mod_cast hd
  have hden : 0 < (d : ℝ) - 1 := by linarith
  have hp : 0 < p := one_div_pos.mpr hden
  have hp' : p ≤ 1 := (div_le_one hden).mpr (by linarith)
  obtain ⟨b, hb, hb'⟩ := exists_between (lt_min one_lt_two ((one_lt_div hp).mpr hr))
  have hb₀ := zero_lt_one.trans hb
  let M := 1 + p * (b - 1)
  have hM : 0 < M := add_pos zero_lt_one (mul_pos hp (sub_pos.mpr hb))
  let a := Real.exp (Real.log M - r * Real.log b)
  have ha : 0 < a := Real.exp_pos _
  refine ⟨a, ha, Real.exp_lt_one_iff.mpr
    (negative_exponent hp hr hb (hb'.trans_le (min_le_right _ _))), ?_⟩
  intro n k hk
  have hmk : M ^ n ≤ a ^ n * b ^ k := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    unfold a
    rw [Real.log_exp]
    linarith only [mul_le_mul_of_nonneg_right hk (Real.log_pos hb).le]
  have bound := average_exp_bound hp.le hp' hb (hb'.le.trans (min_le_left _ _)) n 0 k
  rw [pow_zero, mul_one] at bound
  refine bound.trans ((mul_le_mul_of_nonneg_left hmk (by positivity)).trans_eq ?_)
  rw [mul_left_comm, ← mul_pow, div_mul_cancel₀ _ hb₀.ne']

end E17.Box
