module

public import LeanPlayground.E17.RefineOverlap

/-!
# A strict converse from fourth moments at small product overlap

If a leaf has a large pairing after the resolvent cutoff, its support
vector has small overlap with all products. Thus an exponential improvement
restricted to these vectors suffices. On the other leaves, the target
bound for the pairing already holds.
-/

@[expose] public noncomputable section
namespace E17.Refine
open Matrix Filter

/-- Uniform exponential improvement on the low-overlap part of the support. -/
def Improved : Prop :=
  ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ (n : ℕ) (v : word 3 n → ℂ), small v →
    (8 : ℝ)^n * eighth (code (basis3 n) v) ≤ b^n * (hs2 (code (basis3 n) v))^4

/-- A cutoff of at least 27/17 suffices to force the overlap condition. -/
private theorem cutoff {b : ℝ} (hb : 0 < b) (hb' : b < 1) :
    ∃ a c : ℝ, 27/17 ≤ a ∧ a^5 < 81/8 ∧ b ≤ c ∧ a^5 * 8 = c * 3^4 := by
  let c := max b ((27/17)^5 * 8 / 81)
  have hbc : b ≤ c := le_max_left _ _
  have hc : 0 < c := hb.trans_le hbc
  have hc' : c < 1 := max_lt hb' (by norm_num)
  let a := Real.exp (Real.log (c * (81/8)) / 5)
  have ha : 0 < a := Real.exp_pos _
  have he : a^5 = c * (81/8) := by
    unfold a
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num), Real.exp_log]
    positivity
  refine ⟨a, c, ?_, by rw [he]; linarith, hbc, by rw [he]; ring⟩
  apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) ha.le
  rw [he]
  have : (27/17)^5 * 8 / 81 ≤ c := le_max_right _ _
  linarith

private theorem budget_aux {a c : ℝ} (ha : 27/17 ≤ a) (he : a^5 * 8 = c * 3^4)
    (hpur : ∀ (n : ℕ) (v : word 3 n → ℂ), small v →
      (8 : ℝ)^n * eighth (code (basis3 n) v) ≤ c^n * (hs2 (code (basis3 n) v))^4)
    {n k : ℕ} {s : ℝ} (hs : TwoTraces (copies 3 n) k s) :
    s ≤ 4 * a^n := by
  have ha0 : 0 < a := by linarith
  have eq : (a^n)^5 * (8:ℝ)^n = c^n * ((3:ℝ)^n)^4 := by
    rw [← pow_mul, mul_comm n 5, pow_mul, ← mul_pow, he, mul_pow, ← pow_mul, mul_comm 4 n, pow_mul]
  refine strong_budget_of_large (by positivity) eq ?_ hs
  intro O _ _ A B Q hQ hqa hf
  obtain ⟨v, hv, _⟩ := cube_support n _ ⟨cut A Q B, rfl⟩
  rw [hv]
  apply hpur n v
  apply overlap_small A B Q hQ hqa v hv
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ha n) (by positivity))
    (mul_nonneg (hs2_nonneg A) (hs2_nonneg B))) hf

private theorem rate_bound {ok : ℕ → ℕ → ℝ → Prop}
    (h : ∀ n k ε, ok n k ε → budgetBlock n k ε)
    {a : ℝ} (ha : 27/17 ≤ a)
    (hb : ∀ {n k : ℕ} {s : ℝ}, TwoTraces (copies 3 n) k s → s ≤ 4 * a^n) :
    rate ok ≤ Real.log a / Real.log 2 ∧ fixedRate ok ≤ Real.log a / Real.log 2 := by
  have ha0 : 0 < a := by linarith
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hz : 0 ≤ Real.log a / Real.log 2 := div_nonneg (Real.log_nonneg (by linarith)) h₂.le
  have upper (x : ℝ) (hx : ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, x*n ≤ (k:ℝ)+1 ∧ ok n k (1/2)) :
      x ≤ Real.log a / Real.log 2 := by
    rw [le_div_iff₀ h₂]
    by_contra! hlt
    have ht : Tendsto (fun n : ℕ => (x * Real.log 2 - Real.log a) * n) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hlt)
    obtain ⟨n, hn, k, hk, hok⟩ := ((ht.eventually
      (eventually_gt_atTop (Real.log 8 + Real.log 2))).and hx).exists
    obtain ⟨s, hs, hle⟩ := h n k _ hok
    have hu : (2:ℝ)^k ≤ 8 * a^n := by linarith only [hle, hb hs]
    have hl := Real.log_le_log (by positivity) hu
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at hl
    linarith only [hn, hl, mul_le_mul_of_nonneg_right hk h₂.le]
  constructor
  · apply csSup_le (s := insert 0 {r | Achievable ok r}) ⟨0, Set.mem_insert _ _⟩
    rintro x (rfl | hx)
    · exact hz
    apply upper
    filter_upwards [hx.2 (1/2) (by norm_num)] with n hn
    obtain ⟨k, hk, hok⟩ := hn
    exact ⟨k, by linarith, hok⟩
  · apply csSup_le (s := insert 0 {r : ℝ | 0 ≤ r ∧ ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n : ℕ in atTop, ok n ⌊r*n⌋₊ δ}) ⟨0, Set.mem_insert _ _⟩
    rintro x (rfl | ⟨_, hx⟩)
    · exact hz
    apply upper
    filter_upwards [hx (1/2) (by norm_num)] with n hn
    exact ⟨⌊x*n⌋₊, by linarith [Nat.sub_one_lt_floor (x*n)], hn⟩

private theorem rate_gap {a : ℝ} (ha : 27/17 ≤ a) (ha' : a^5 < 81/8) :
    Real.log a / Real.log 2 < Real.log (81/8) / (5 * Real.log 2) := by
  have ha0 : 0 < a := by linarith
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hl := Real.log_lt_log (by positivity) ha'
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  rw [div_lt_div_iff₀ h₂ (by positivity)]
  linarith only [mul_lt_mul_of_pos_right hl h₂]

/-- One uniform exponential bound serves every length and every output size. -/
theorem budget_of_improved (hi : Improved) :
    ∃ a : ℝ, 27/17 ≤ a ∧ a^5 < 81/8 ∧
      ∀ {n k : ℕ} {s : ℝ}, TwoTraces (copies 3 n) k s → s ≤ 4 * a^n := by
  obtain ⟨b, hb, hb', hpur⟩ := hi
  obtain ⟨a, c, ha, ha', hbc, he⟩ := cutoff hb hb'
  refine ⟨a, ha, ha', ?_⟩
  intro n k s hs
  refine budget_aux ha he ?_ hs
  intro m v hv
  exact (hpur m v hv).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hb.le hbc m) (by positivity))

private theorem strict_rate {ok : ℕ → ℕ → ℝ → Prop}
    (h : ∀ n k ε, ok n k ε → budgetBlock n k ε)
    (hi : Improved) : rate ok < Real.log (81/8) / (5 * Real.log 2) ∧
      fixedRate ok < Real.log (81/8) / (5 * Real.log 2) := by
  obtain ⟨a, ha, ha', hb⟩ := budget_of_improved hi
  obtain ⟨hu, hv⟩ := rate_bound h ha hb
  exact ⟨hu.trans_lt (rate_gap ha ha'), hv.trans_lt (rate_gap ha ha')⟩

theorem strict_of_improved (hi : Improved) : D 3 < Real.log (81/8) / (5 * Real.log 2) :=
  (strict_rate (ok := block 3) (fun _ _ _ h => h.budget) hi).1

theorem sep_strict_of_improved (hi : Improved) :
    rate sepBlock < Real.log (81/8) / (5 * Real.log 2) :=
  (strict_rate sep_budget hi).1

theorem sep_fixed_strict_of_improved (hi : Improved) :
    fixedRate sepBlock < Real.log (81/8) / (5 * Real.log 2) :=
  (strict_rate sep_budget hi).2

end E17.Refine
