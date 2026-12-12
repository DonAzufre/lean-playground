module

public import LeanPlayground.E17.MergeProfile
public import LeanPlayground.E17.ResultsSummary

/-!
# What finite rate data and scalar transfers leave undetermined

Starting with any finite prefix of the operational rates, take their
pointwise maximum with a reciprocal affine function. The added function
can approach any prescribed rescaled limit from the actual limit up to
the logarithmic negativity bound. The denominator offset keeps it below
the given prefix.

These are mathematical comparison functions. No protocol realizing the
extra rates is asserted.
-/

@[expose] public noncomputable section
namespace E17.Estimate
open Filter
open scoped Topology

/-- Scalar information retained by the comparison, including the finite prefix. -/
structure Compatible (N : ℕ) (ℓ : ℝ) (f : ℕ → ℝ) : Prop where
  agrees : ∀ d, d ≤ N → f d = LOCC d
  dominates : ∀ d, LOCC d ≤ f d
  transfer : ∀ {d k : ℕ}, 2 ≤ k → k < d → ∀ {r : ℝ}, 0 < r →
    r < ((d:ℝ)-2)/(d-1) → keepProb d k r * f k - mergeCost d r ≤ f d
  negativity : ∀ d, 2 ≤ d → f d ≤ Real.log (1 + 2 / (d:ℝ)) / Real.log 2
  antitone : AntitoneOn f (Set.Ici 2)
  strict : StrictMonoOn (fun d : ℕ => ((d:ℝ)-1) * f d) (Set.Ici 2)
  gap : ∀ d : ℕ, 2 ≤ d →
    ((d:ℝ)-1) * f d + 1 / (30 * ((d:ℝ)-1) * (1 + Real.log ((d:ℝ)-1))) < ℓ
  supremum : sSup ((fun d : ℕ => ((d:ℝ)-1) * f d) '' Set.Ici 2) = ℓ
  limit : Tendsto (fun d : ℕ => (d:ℝ) * f d) atTop (𝓝 ℓ)

def tailRate (N : ℕ) (ℓ : ℝ) (d : ℕ) : ℝ :=
  1 / (ℓ⁻¹ * ((d:ℝ)-1) + N)

def delayed (N : ℕ) (ℓ : ℝ) (d : ℕ) : ℝ :=
  if d < 2 then LOCC d else max (LOCC d) (tailRate N ℓ d)

variable {N d k : ℕ} {ℓ : ℝ}

private theorem tail_negativity (hN : 4 ≤ N) (hℓ : 0 < ℓ) (hu : ℓ ≤ 2 / Real.log 2)
    (hd : 2 ≤ d) : tailRate N ℓ d ≤ Real.log (1 + 2 / (d:ℝ)) / Real.log 2 := by
  have hN' : 4 ≤ (N:ℝ) := by exact_mod_cast hN
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := by linarith
  have ht : 0 < (d:ℝ)-1 := by linarith
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have ha : Real.log 2 / 2 ≤ ℓ⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (by norm_num) hℓ]
    linarith only [(le_div_iff₀ hl).mp hu]
  have hlog : 2 / ((d:ℝ)+2) ≤ Real.log (1 + 2 / (d:ℝ)) := by
    refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos (by positivity))
    field_simp
    ring
  apply le_trans _ (div_le_div_of_nonneg_right hlog hl.le)
  unfold tailRate
  rw [div_le_div_iff₀ (by positivity) hl, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ha ht.le, hN', Real.log_two_lt_d9]

private theorem tail_strict (hN : 4 ≤ N) (hℓ : 0 < ℓ) :
    StrictMonoOn (fun d : ℕ => ((d:ℝ)-1) * tailRate N ℓ d) (Set.Ici 2) := by
  intro k hk d hd h
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast (show 2 ≤ k from hk)
  have h' : (k:ℝ) < d := by exact_mod_cast h
  have hk0 : 0 < (k:ℝ)-1 := by linarith
  have hd0 : 0 < (d:ℝ)-1 := by linarith
  simp only [tailRate, ← mul_div_assoc, mul_one]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_right h' hn]

private theorem tail_gap (hN : 4 ≤ N) (hℓ : 1 ≤ ℓ) (hd : 2 ≤ d) :
    ((d:ℝ)-1) * tailRate N ℓ d + 1 / (30 * ((d:ℝ)-1) * (1 + Real.log ((d:ℝ)-1))) < ℓ := by
  have hn : 4 ≤ (N:ℝ) := by exact_mod_cast hN
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have ht : 0 < (d:ℝ)-1 := by linarith
  have hl : 0 < ℓ := by linarith
  have hlog := Real.log_nonneg (by linarith : 1 ≤ (d:ℝ)-1)
  have ha : tailRate N ℓ d ≤ ℓ / d := by
    rw [tailRate, div_le_div_iff₀ (by positivity) (by positivity), mul_add,
      ← mul_assoc, mul_inv_cancel₀ hl.ne']
    nlinarith
  have hb : 1 / (30 * ((d:ℝ)-1) * (1 + Real.log ((d:ℝ)-1))) < ℓ / d := by
    apply lt_of_lt_of_le _ (div_le_div_of_nonneg_right hℓ (by positivity))
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith
  refine (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ha ht.le) hb).trans_eq ?_
  have hd0 : 0 < (d:ℝ) := by linarith
  field_simp
  ring

private theorem tail_limit (N : ℕ) (hℓ : 0 < ℓ) :
    Tendsto (fun d : ℕ => (d:ℝ) * tailRate N ℓ d) atTop (𝓝 ℓ) := by
  have h : Tendsto (fun d : ℕ => ((N:ℝ)-ℓ⁻¹)/(d:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he := ((tendsto_const_nhds (x := ℓ⁻¹)).add h).inv₀ (by simp [hℓ.ne'])
  rw [add_zero, inv_inv] at he
  apply he.congr'
  filter_upwards [eventually_ge_atTop 2] with d hd
  have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp [tailRate]
  rw [← mul_div_assoc, mul_one, add_div' _ _ _ hd0.ne', inv_div]
  congr 1
  ring

/-- The same scalar comparisons allow every target between the true limit
and the negativity ceiling, even with arbitrarily long exact prefixes. -/
theorem delayed_compatible (hN : 4 ≤ N) (hL : L ≤ ℓ) (hu : ℓ ≤ 2 / Real.log 2) :
    Compatible N ℓ (delayed N ℓ) := by
  have hℓ := convergence.1.trans hL
  have hpos : 0 < ℓ := by linarith
  have hn : 4 ≤ (N:ℝ) := by exact_mod_cast hN
  have eq {d : ℕ} (hd : 2 ≤ d) :
      delayed N ℓ d = max (LOCC d) (tailRate N ℓ d) := ite_eq_right (not_lt.mpr hd)
  have agree (d : ℕ) (hd : d ≤ N) : delayed N ℓ d = LOCC d := by
    by_cases h : d < 2
    · exact ite_eq_left h
    have hd' := not_lt.mp h
    have ht : 0 < (d:ℝ)-1 := by
      have h2 : 2 ≤ (d:ℝ) := by exact_mod_cast hd'
      linarith
    rw [eq hd', max_eq_left_iff, LOCC_eq hd']
    refine le_trans (one_div_le_one_div_of_le ht ?_) (distill_lower hd')
    have hdN : (d:ℝ) ≤ N := by exact_mod_cast hd
    linarith only [hdN, mul_nonneg (inv_pos.mpr hpos).le ht.le]
  have neg (d : ℕ) (hd : 2 ≤ d) :
      delayed N ℓ d ≤ Real.log (1 + 2 / (d:ℝ)) / Real.log 2 := by
    rw [eq hd, LOCC_eq hd]
    exact max_le (distill_upper d hd) (tail_negativity hN hpos hu hd)
  have strict : StrictMonoOn (fun d : ℕ => ((d:ℝ)-1) * delayed N ℓ d) (Set.Ici 2) := by
    intro k hk d hd h
    have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast (show 2 ≤ k from hk)
    have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast (show 2 ≤ d from hd)
    dsimp only
    rw [eq hk, eq hd, mul_max_of_nonneg _ _ (by linarith : 0 ≤ (k:ℝ)-1),
      mul_max_of_nonneg _ _ (by linarith : 0 ≤ (d:ℝ)-1)]
    exact max_lt_max (LOCC_strict hk hd h) (tail_strict hN hpos hk hd h)
  have lim : Tendsto (fun d : ℕ => (d:ℝ) * delayed N ℓ d) atTop (𝓝 ℓ) := by
    have hh := LOCC_convergence.max (tail_limit N hpos)
    rw [max_eq_right hL] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop 2] with d hd
    rw [eq hd, mul_max_of_nonneg _ _ (by positivity)]
  refine ⟨agree, ?_, ?_, neg, ?_, strict, ?_, ?_, lim⟩
  · intro d
    unfold delayed
    split
    · exact le_rfl
    · exact le_max_left _ _
  · intro d k hk hd r hr hr'
    rw [eq hk, eq (hk.trans hd.le)]
    rcases le_total (LOCC k) (tailRate N ℓ k) with h|h
    · rw [max_eq_right h]
      exact le_max_of_le_right (profile_step (inv_pos.mpr hpos) (by linarith : 0.102018344 ≤ (N:ℝ))
        (by linarith [inv_pos.mpr hpos]) hk hd hr hr')
    · rw [max_eq_left h]
      exact le_max_of_le_left (compression_transfer hk hd hr hr')
  · intro k hk d hd h
    have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast (show 2 ≤ k from hk)
    have ht : 0 < (k:ℝ)-1 := by linarith
    rw [eq hk, eq hd]
    exact max_le_max (LOCC_antitone hk hd h) (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (mul_le_mul_of_nonneg_left
        (sub_le_sub (Nat.cast_le.mpr h) le_rfl) (inv_pos.mpr hpos).le) _))
  · intro d hd
    rw [eq hd]
    rcases le_total (LOCC d) (tailRate N ℓ d) with h|h
    · rw [max_eq_right h]
      exact tail_gap hN hℓ hd
    · rw [max_eq_left h]
      exact (quantitative_gap hd).trans_le hL
  · have h₂ : 1 ≤ delayed N ℓ 2 := by
      rw [agree 2 (by omega), LOCC_eq le_rfl, distill_two]
    have hstep (d : ℕ) (hd : 2 ≤ d) :
        (d:ℝ) * delayed N ℓ (d+1) ≥ ((d:ℝ)-1) * delayed N ℓ d := by
      simpa using (strict hd (show 2 ≤ d+1 by omega) (Nat.lt_succ_self d)).le
    exact tendsto_nhds_unique (asymptotics _ h₂ hstep neg).2.2 lim

/-- No finite prefix plus these scalar constraints rules out the upper endpoint. -/
theorem delayed_profile (hN : 4 ≤ N) :
    ∃ f : ℕ → ℝ, Compatible N (2 / Real.log 2) f :=
  ⟨_, delayed_compatible hN convergence.2.1 le_rfl⟩

/-- Exact range of limits among the compatible majorants of the operational rates. -/
theorem compatible_iff (hN : 4 ≤ N) :
    (∃ f, Compatible N ℓ f) ↔ L ≤ ℓ ∧ ℓ ≤ 2 / Real.log 2 := by
  constructor
  · rintro ⟨f, hf⟩
    constructor
    · exact le_of_tendsto_of_tendsto LOCC_convergence hf.limit
        (Eventually.of_forall fun d => mul_le_mul_of_nonneg_left (hf.dominates d) (by positivity))
    · rw [← hf.supremum]
      refine csSup_le ⟨_, 2, Set.self_mem_Ici, rfl⟩ ?_
      rintro _ ⟨d, hd, rfl⟩
      exact scaled_upper f hf.negativity hd
  · rintro ⟨hL, hu⟩
    exact ⟨_, delayed_compatible hN hL hu⟩

end E17.Estimate
