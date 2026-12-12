module

public import LeanPlayground.E17.Collect
public import LeanPlayground.E17.Asymptotics

/-!
# Two-way distillation on antisymmetric states

The arguments here instantiate the rate lemmas with finite trees of local
instruments. In particular neither the one-copy conversion nor the multi-copy
converse is assumed as a hypothesis of the limit theorem.
-/
@[expose] public noncomputable section
namespace E17
open Filter
open scoped Topology

/-- Two-way distillable entanglement of the antisymmetric state, in ebits
per input. Only dimensions d ≥ 2 have a normalised input. -/
def D (d : ℕ) : ℝ := rate (block d)

/-- A dimension-independent description of the limit. -/
def L : ℝ := sSup ((fun d : ℕ => ((d : ℝ) - 1) * D d) '' Set.Ici 2)

theorem distill_upper (d : ℕ) (hd : 2 ≤ d) :
    D d ≤ Real.log (1 + 2 / (d : ℝ)) / Real.log 2 :=
  rate_upper (block_converse hd)

theorem distill_two : D 2 = 1 := by
  apply le_antisymm
  · have h := distill_upper 2 le_rfl
    rw [show 1 + 2 / ((2 : ℕ) : ℝ) = 2 by norm_num,
      div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'] at h
    exact h
  · apply le_rate_of_achievable (rate_bddAbove (block_converse (d := 2) le_rfl))
    refine ⟨zero_le_one, fun ε hε => Eventually.of_forall fun n =>
      ⟨n, by simp, _, bell_score n, ?_⟩⟩
    exact mul_le_of_le_one_right (by positivity) (by linarith)

theorem block_transfer {d : ℕ} (hd : 2 ≤ d) (q : ℝ) (hq : 0 < q) (hqp : q < fraction d)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, block d ⌊q*n⌋₊ k (ε/2) → block (d+1) n k ε := by
  have hp := fraction_bounds hd
  filter_upwards [win_eventually hq.le hqp hp.2 (show 0 < ε/2 by positivity)] with n hn
  rintro k ⟨s, hs, hle⟩
  refine ⟨_, collect hd n _ hs, ?_⟩
  obtain ⟨hw,hw'⟩ := win_bounds hp.1.le hp.2 n ⌊q*n⌋₊
  apply le_trans _ (mul_le_mul_of_nonneg_left hle hw)
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith only [hn, mul_le_mul_of_nonneg_right hw' hε.le]

theorem distill_step (d : ℕ) (hd : 2 ≤ d) :
    (d : ℝ) * D (d+1) ≥ ((d : ℝ)-1) * D d := by
  have hp := fraction_bounds hd
  have h := rate_transfer hp.1 hp.2
    (rate_bddAbove (block_converse (d := d+1) (by omega))) (block_transfer hd)
  change (((d:ℝ)-1) / d) * D d ≤ D (d+1) at h
  have hpos : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  rwa [div_mul_eq_mul_div, div_le_iff₀ hpos, mul_comm (D (d+1))] at h

theorem distill_monotone :
    MonotoneOn (fun d : ℕ => ((d:ℝ)-1) * D d) (Set.Ici 2) :=
  scaled_monotone D distill_step

theorem distill_lower {d : ℕ} (hd : 2 ≤ d) : 1 / ((d:ℝ) - 1) ≤ D d :=
  lower_bound D distill_two.ge distill_step hd

theorem distill_three : 1 / 2 ≤ D 3 ∧ D 3 ≤ Real.log (5/3) / Real.log 2 := by
  constructor
  · convert distill_lower (d := 3) (by decide) using 1
    norm_num
  · have h := distill_upper 3 (by decide)
    rwa [show 1 + 2 / ((3 : ℕ) : ℝ) = 5/3 by norm_num] at h

/-- The convergence component of E17. No operational or analytic hypotheses. -/
theorem convergence :
    1 ≤ L ∧ L ≤ 2 / Real.log 2 ∧ Tendsto (fun d : ℕ => (d : ℝ) * D d) atTop (𝓝 L) :=
  asymptotics D distill_two.ge distill_step distill_upper

theorem scaled_le_limit {d : ℕ} (hd : 2 ≤ d) : ((d:ℝ)-1) * D d ≤ L := by
  refine le_csSup ?_ ⟨d, hd, rfl⟩
  refine ⟨2 / Real.log 2, ?_⟩
  rintro _ ⟨i, hi, rfl⟩
  exact scaled_upper D distill_upper hi

/-- The conjectural lower endpoint of the limit is equivalent to
simultaneous sharpness of the finite-dimensional lower bounds. -/
theorem limit_one_iff : L = 1 ↔ ∀ d : ℕ, 2 ≤ d → D d = 1 / ((d:ℝ)-1) := by
  constructor
  · intro e d hd
    have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
    refine le_antisymm ?_ (distill_lower hd)
    rw [le_div_iff₀ (by linarith : 0 < (d:ℝ)-1), mul_comm]
    exact (scaled_le_limit hd).trans_eq e
  · intro h
    refine le_antisymm (csSup_le ⟨_, 2, Set.self_mem_Ici, rfl⟩ ?_) convergence.1
    rintro _ ⟨i, hi, rfl⟩
    have hi' : 2 ≤ (i:ℝ) := by exact_mod_cast (show 2 ≤ i from hi)
    change ((i:ℝ)-1) * D i ≤ 1
    rw [h i hi, mul_div_cancel₀ _ (by linarith : (i:ℝ)-1 ≠ 0)]

end E17
