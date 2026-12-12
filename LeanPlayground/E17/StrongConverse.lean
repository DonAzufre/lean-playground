module

public import LeanPlayground.E17.FourthMoment
public import LeanPlayground.E17.ProductTensor
public import LeanPlayground.E17.RunProduct
public import LeanPlayground.E17.StrongCut

/-!
# A finite-block strong converse

The independent product of protocols preserves completeness and multiplies
the Bell scores. Applying the dimension-independent bound to arbitrarily
many repetitions removes its constant factor, even at a fixed block length.
-/

@[expose] public noncomputable section
namespace E17
open Filter
open scoped Topology

variable {n k : ℕ} {s δ : ℝ}

theorem SepScore.pow (h : SepScore n k s) {t : ℕ} (ht : 0 < t) :
    SepScore (n*t) (k*t) (s^t) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hz : t = 0
    · simpa [hz] using h
    rw [Nat.mul_succ, Nat.mul_succ, pow_succ]
    exact (ih (Nat.pos_of_ne_zero hz)).mul h

/-- Independent products of a complete product-Kraus family remove any
length-independent prefactor in a two-trace estimate. -/
theorem SepScore.bound_of_budget (h : SepScore n k s) {a C : ℝ}
    (ha : 0 < a) (hc : 1 ≤ C)
    (hb : ∀ {m l : ℕ} {z : ℝ}, TwoTraces (copies 3 m) l z → z ≤ C * a^m) :
    s ≤ a^n := by
  by_contra! hlt
  have hu : 1 < s / a^n := (one_lt_div (by positivity)).mpr hlt
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt C hu
  have ht' : 0 < t := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, pow_zero] at ht
    exact ht.not_ge hc
  have hx := hb (h.pow ht').budget
  rw [pow_mul] at hx
  rw [div_pow, lt_div_iff₀ (by positivity)] at ht
  exact ht.not_ge hx

/-- No asymptotic notation and no multiplicative prefactor. -/
theorem SepScore.bound (h : SepScore n k s) :
    s ≤ Real.exp ((n:ℝ) * Real.log (81/8) / 5) := by
  have he (m : ℕ) : Real.exp ((m:ℝ) * Real.log (81/8) / 5) =
      Real.exp (Real.log (81/8) / 5) ^ m := by
    rw [mul_div_assoc, Real.exp_nat_mul]
  rw [he]
  apply h.bound_of_budget (Real.exp_pos _) (by norm_num : (1:ℝ) ≤ 4)
  intro m l z hz
  rw [← he]
  exact strong_budget (fourth_purity m) hz

theorem SepScore.fidelity (h : SepScore n k s) :
    s / (2:ℝ)^k ≤ Real.exp ((n:ℝ) * Real.log (81/8) / 5 - k * Real.log 2) := by
  rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  exact div_le_div_of_nonneg_right h.bound (by positivity)

/-- Finite adaptive local operations produce a complete product family. -/
theorem Run.toSepScore {S : Bi (Out k)} (h : Run (Out k) (copies 3 n) S) :
    SepScore n k (overlap S) := by
  obtain ⟨I, inst, A, B, ht, rfl⟩ := h.productTP
  exact SepScore.of_product ht (Fintype.card_fin _)

/-- The probability of passing the test for k ideal Bell pairs. -/
theorem Run.bell_bound {S : Bi (Out k)} (h : Run (Out k) (copies 3 n) S) :
    (bellProj (Out k) * S).trace.re ≤
      Real.exp ((n:ℝ) * Real.log (81/8) / 5 - k * Real.log 2) := by
  rw [bell_test]
  simpa only [Out, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using h.toSepScore.fidelity

theorem sep_error (h : sepBlock n k δ) :
    1 - Real.exp ((n:ℝ) * Real.log (81/8) / 5 - k * Real.log 2) ≤ δ := by
  obtain ⟨l, A, B, ht, he⟩ := h
  have hb := (SepScore.of_product ht (k := k) (Fintype.card_fin _)).fidelity
  have herr := he.bell_error
  simp only [Out, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at herr
  exact (sub_le_sub_left hb _).trans herr

theorem prepares.sep (h : prepares 3 n k δ) : sepBlock n k δ := by
  obtain ⟨S, r, e⟩ := h
  obtain ⟨l, A, B, ht, rfl⟩ := r.productTP_fin
  exact ⟨l, A, B, ht, e⟩

theorem closure_error (h : preparesClosure 3 n k δ) :
    1 - Real.exp ((n:ℝ) * Real.log (81/8) / 5 - k * Real.log 2) ≤ δ :=
  le_of_forall_pos_le_add fun _ hη => sep_error (h.approx hη).sep

/-- Above the threshold, the probability of passing the Bell test tends
to zero even if the protocol, output size and number of rounds vary. -/
theorem strong_converse {x : ℝ} (hx : Real.log (81/8) / (5*Real.log 2) < x)
    {length : ℕ → ℕ} (hl : ∀ᶠ n : ℕ in atTop, x * n ≤ (length n : ℝ))
    {S : (n : ℕ) → Bi (Out (length n))}
    (hr : ∀ n, Run (Out (length n)) (copies 3 n) (S n)) :
    Tendsto (fun n => (bellProj (Out (length n)) * S n).trace.re) atTop (𝓝 0) := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ (by positivity)] at hx
  have ht : Tendsto (fun n : ℕ => (x * Real.log 2 - Real.log (81/8) / 5) * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht))
  · filter_upwards with n
    rw [bell_test]
    exact div_nonneg (overlap_bounds ((hr n).psd (copies_state (by decide) n).1)).1
      (Nat.cast_nonneg _)
  · filter_upwards [hl] with n hn
    refine (hr n).bell_bound.trans (Real.exp_le_exp.mpr ?_)
    simp only [Function.comp_apply]
    linarith only [mul_le_mul_of_nonneg_right hn h2.le]

end E17
