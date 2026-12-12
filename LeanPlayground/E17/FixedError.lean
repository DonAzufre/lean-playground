module

public import LeanPlayground.E17.FourFinite
public import LeanPlayground.E17.RefinedConverse

/-!
# Finite-length error bounds for the closure of protocol outputs

A single exponent applies at every error tolerance below one. At fixed
tolerance the output length can exceed n times this exponent by at most
a constant independent of the block length and the number of rounds.
-/

@[expose] public noncomputable section
namespace E17
open Filter

def LengthBound (d : ℕ) (R : ℝ) : Prop :=
  ∀ {n k : ℕ} {δ : ℝ}, δ < 1 → preparesClosure d n k δ →
    (k:ℝ) ≤ n * R - Real.log (1-δ) / Real.log 2

private theorem of_block_bound {d : ℕ} {a : ℝ} (ha : 0 < a)
    (h : ∀ {n k : ℕ} {δ : ℝ}, prepares d n k δ → (2:ℝ)^k * (1-δ) ≤ a^n) :
    LengthBound d (Real.log a / Real.log 2) := by
  intro n k δ hδ hp
  have ht : 1 - a^n/(2:ℝ)^k ≤ δ := by
    apply le_of_forall_pos_le_add
    intro η hη
    rw [sub_le_comm, le_div_iff₀ (by positivity), mul_comm]
    exact h (hp.approx hη)
  have hl := Real.log_le_log (sub_pos.mpr hδ) (sub_le_comm.mp ht)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
  rw [← mul_div_assoc, ← sub_div, le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))]
  linarith

theorem length_negativity {d : ℕ} (hd : 2 ≤ d) :
    LengthBound d (Real.log (1 + 2 / (d:ℝ))/Real.log 2) :=
  of_block_bound (by positivity) fun h => block_converse hd _ _ _ h.to_block

theorem LengthBound.of_sep_bound {d : ℕ} {a : ℝ} (ha : 0 < a)
    (h : ∀ {n k : ℕ} {s : ℝ}, SepScoreAt d n k s → s ≤ a^n) :
    LengthBound d (Real.log a / Real.log 2) := by
  apply of_block_bound ha
  rintro n k δ ⟨S, r, e⟩
  have he := e.bell_error
  simp only [Out, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at he
  rw [mul_comm]
  exact ((le_div_iff₀ (by positivity)).mp (sub_le_comm.mp he)).trans (h r.toSepScoreAt)

theorem length_four : LengthBound 4 (Real.log (10079402/2109375) / (4 * Real.log 2)) := by
  rw [← div_div, ← Real.log_exp (Real.log (10079402/2109375) / 4)]
  exact LengthBound.of_sep_bound (Real.exp_pos _) four_sep_score

theorem length_three :
    ∃ R : ℝ, R < Real.log (81/8) / (5 * Real.log 2) ∧ LengthBound 3 R := by
  obtain ⟨a, ha, ha', hb⟩ := strict_fourth_finite
  have ha₀ : 0 < a := by linarith
  refine ⟨_, ?_, LengthBound.of_sep_bound ha₀ hb⟩
  have ht := Real.log_lt_log (by positivity) ha'
  rw [Real.log_pow, Nat.cast_ofNat] at ht
  have h₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  rw [div_lt_div_iff₀ h₂ (by positivity)]
  linarith only [mul_lt_mul_of_pos_right ht h₂]

/-- Uniform over all sufficiently long input blocks and all output lengths
above the chosen rate. Even a fixed error strictly below one is impossible. -/
theorem LengthBound.eventually_impossible {d : ℕ} {R x δ : ℝ}
    (h : LengthBound d R) (hx : R < x) (hδ : δ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, x * n ≤ (k:ℝ) → ¬ preparesClosure d n k δ := by
  have ht : Tendsto (fun n : ℕ => (x-R) * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hx)
  filter_upwards [ht.eventually (eventually_gt_atTop (-(Real.log (1-δ)/Real.log 2)))] with n hn
  intro k hk hp
  linarith only [h hδ hp, hk, hn]

end E17
