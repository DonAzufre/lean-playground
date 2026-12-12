module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From finite-block protocols to asymptotic distillation rates

A fixed nonzero target overlap suffices for the converse. A heralded
conversion with success probability `p` transfers every strictly smaller
rate, paying for the floor in the number of retained inputs. Applying the
result to successive dimensions yields monotonicity of the rescaled rate
and a supremum formula for the limit.
-/

@[expose] public noncomputable section

namespace E17

open Filter
open scoped Topology

/-- With arbitrarily small error, every sufficiently long input block of
length `n` can produce at least `r * n` Bell pairs. -/
def Achievable (ok : ℕ → ℕ → ℝ → Prop) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, r * n ≤ (k : ℝ) ∧ ok n k ε

/-- The supremum of achievable rates, including zero. -/
def rate (ok : ℕ → ℕ → ℝ → Prop) : ℝ := sSup (insert 0 {r | Achievable ok r})

variable {ok ok' : ℕ → ℕ → ℝ → Prop}

theorem rate_nonneg (ok : ℕ → ℕ → ℝ → Prop) : 0 ≤ rate ok := by
  by_cases hb : BddAbove (insert 0 {r | Achievable ok r})
  · exact le_csSup hb (Set.mem_insert _ _)
  · rw [rate, csSup_of_not_bddAbove hb, Real.sSup_empty]

theorem le_rate_of_achievable {r : ℝ} (hb : BddAbove (insert 0 {r | Achievable ok r}))
    (hr : Achievable ok r) : r ≤ rate ok :=
  le_csSup hb (Set.mem_insert_of_mem _ hr)

private theorem rate_le {u : ℝ} (hu : 0 ≤ u) (h : ∀ r, Achievable ok r → r ≤ u) :
    rate ok ≤ u := by
  refine csSup_le ⟨0, Set.mem_insert _ _⟩ ?_
  rintro r (rfl | hr)
  · exact hu
  · exact h r hr

section Converse

variable {d : ℕ}
    (h : ∀ (n k : ℕ) (ε : ℝ), ok n k ε →
      (2 : ℝ) ^ k * (1 - ε) ≤ (1 + 2 / (d : ℝ)) ^ n)

include h in
/-- A fixed error of one half costs only one Bell pair in the logarithmic
bound. An achievable rate cannot exceed this bound in the limit. -/
theorem Achievable.upper {r : ℝ} (hr : Achievable ok r) :
    r ≤ Real.log (1 + 2 / (d : ℝ)) / Real.log 2 := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ htwo]
  by_contra! hlt
  have ht : Tendsto (fun n : ℕ => (r * Real.log 2 - Real.log (1 + 2 / (d : ℝ))) * n)
      atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hlt)
  obtain ⟨n, hn, k, hk, hok⟩ := ((ht.eventually (eventually_gt_atTop (Real.log 2))).and
    (hr.2 (1 / 2) (by norm_num))).exists
  have hpow := h n k (1 / 2) hok
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← div_eq_mul_one_div] at hpow
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_div (by positivity) (by norm_num), Real.log_pow, Real.log_pow] at hlog
  linarith only [hn, hlog, mul_le_mul_of_nonneg_right hk htwo.le]

private theorem log_ratio_nonneg (d : ℕ) : 0 ≤ Real.log (1 + 2 / (d : ℝ)) / Real.log 2 :=
  div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
    (Real.log_nonneg (by norm_num))

include h in
theorem rate_bddAbove : BddAbove (insert 0 {r | Achievable ok r}) := by
  refine ⟨Real.log (1 + 2 / (d : ℝ)) / Real.log 2, ?_⟩
  rintro r (rfl | hr)
  · exact log_ratio_nonneg d
  · exact Achievable.upper h hr

include h in
theorem rate_upper : rate ok ≤ Real.log (1 + 2 / (d : ℝ)) / Real.log 2 :=
  rate_le (log_ratio_nonneg d) fun _ hr => hr.upper h

end Converse

section Transfer

variable {p : ℝ}
    (ht : ∀ q : ℝ, 0 < q → q < p → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, ok' ⌊q * n⌋₊ k (ε / 2) → ok n k ε)

include ht in
/-- Choosing the retained fraction strictly between `s/r` and `p`
absorbs the rounding loss in the retained block length. -/
theorem Achievable.transfer {r s : ℝ} (hr : Achievable ok' r) (hs : 0 ≤ s)
    (hlt : s < p * r) (hp : 0 < p) : Achievable ok s := by
  have hr' : 0 < r := pos_of_mul_pos_right (hs.trans_lt hlt) hp.le
  obtain ⟨q, hq, hqp⟩ := exists_between ((div_lt_iff₀ hr').mpr hlt)
  have hq' := (div_nonneg hs hr'.le).trans_lt hq
  have hgap : 0 < q * r - s := sub_pos.mpr ((div_lt_iff₀ hr').mp hq)
  have hg : Tendsto (fun n : ℕ => (q * r - s) * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hgap
  refine ⟨hs, fun ε hε => ?_⟩
  filter_upwards [ht q hq' hqp ε hε, hg.eventually (eventually_gt_atTop r),
    (tendsto_nat_floor_mul_atTop q hq').eventually (hr.2 (ε / 2) (by positivity))]
    with n htransfer hlarge hn
  obtain ⟨k, hk, hok⟩ := hn
  refine ⟨k, ?_, htransfer k hok⟩
  linarith only [hk, hlarge, mul_lt_mul_of_pos_right (Nat.sub_one_lt_floor (q * n)) hr']

/-- An asymptotically reliable conversion retaining every fraction below
`p` transfers the supremum of the output rates with factor `p`. -/
theorem rate_transfer (hp : 0 < p) (_hp₁ : p ≤ 1)
    (hb : BddAbove (insert 0 {r | Achievable ok r}))
    (htransfer : ∀ q : ℝ, 0 < q → q < p → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, ok' ⌊q * n⌋₊ k (ε / 2) → ok n k ε) :
    p * rate ok' ≤ rate ok := by
  rw [mul_comm, ← le_div_iff₀ hp]
  refine rate_le (div_nonneg (rate_nonneg ok) hp.le) fun r hr => ?_
  rw [le_div_iff₀ hp, mul_comm]
  by_contra! hlt
  obtain ⟨s, hs, hs'⟩ := exists_between hlt
  exact hs.not_ge (le_rate_of_achievable hb
    (hr.transfer htransfer ((rate_nonneg ok).trans hs.le) hs' hp))

end Transfer

section Dimension

variable (D : ℕ → ℝ)

/-- Successive dimension reductions give monotonicity on the physical
range of dimensions. -/
theorem scaled_monotone
    (hstep : ∀ d : ℕ, 2 ≤ d → (d : ℝ) * D (d + 1) ≥ ((d : ℝ) - 1) * D d) :
    MonotoneOn (fun d : ℕ => ((d : ℝ) - 1) * D d) (Set.Ici 2) := by
  apply monotoneOn_nat_Ici_of_le_succ
  intro d hd
  simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using hstep d hd

theorem lower_bound (h₂ : 1 ≤ D 2)
    (hstep : ∀ d : ℕ, 2 ≤ d → (d : ℝ) * D (d + 1) ≥ ((d : ℝ) - 1) * D d)
    {d : ℕ} (hd : 2 ≤ d) : 1 / ((d : ℝ) - 1) ≤ D d := by
  have h₀ : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [div_le_iff₀ (by linarith : 0 < (d : ℝ) - 1), mul_comm]
  have hm := scaled_monotone D hstep (show 2 ∈ Set.Ici (2 : ℕ) from Set.self_mem_Ici) hd hd
  norm_num at hm
  exact h₂.trans hm

theorem scaled_upper
    (hup : ∀ d : ℕ, 2 ≤ d → D d ≤ Real.log (1 + 2 / (d : ℝ)) / Real.log 2)
    {d : ℕ} (hd : 2 ≤ d) : ((d : ℝ) - 1) * D d ≤ 2 / Real.log 2 := by
  have hn : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d : ℝ) := by linarith
  calc
    _ ≤ ((d : ℝ) - 1) * (Real.log (1 + 2 / (d : ℝ)) / Real.log 2) :=
      mul_le_mul_of_nonneg_left (hup d hd) (by linarith)
    _ ≤ (d : ℝ) * (Real.log (1 + 2 / (d : ℝ)) / Real.log 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (log_ratio_nonneg d)
    _ ≤ _ := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
      have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 / (d : ℝ))
      rw [add_sub_cancel_left] at hlog
      exact (mul_le_mul_of_nonneg_left hlog hp.le).trans_eq (mul_div_cancel₀ _ hp.ne')

/-- The rescaled rates have a limit determined exactly by their supremum
over dimensions at least two. The same limit holds with prefactor `d`. -/
theorem asymptotics (h₂ : 1 ≤ D 2)
    (hstep : ∀ d : ℕ, 2 ≤ d → (d : ℝ) * D (d + 1) ≥ ((d : ℝ) - 1) * D d)
    (hup : ∀ d : ℕ, 2 ≤ d → D d ≤ Real.log (1 + 2 / (d : ℝ)) / Real.log 2) :
    let L := sSup ((fun d : ℕ => ((d : ℝ) - 1) * D d) '' Set.Ici 2)
    1 ≤ L ∧ L ≤ 2 / Real.log 2 ∧ Tendsto (fun d : ℕ => (d : ℝ) * D d) atTop (𝓝 L) := by
  let f (d : ℕ) := ((d : ℝ) - 1) * D d
  let S := f '' Set.Ici 2
  let L := sSup S
  have hne : S.Nonempty := ⟨f 2, 2, Set.self_mem_Ici, rfl⟩
  have hupper : ∀ y ∈ S, y ≤ 2 / Real.log 2 := by
    rintro _ ⟨i, hi, rfl⟩
    exact scaled_upper D hup hi
  have hb : BddAbove S := ⟨_, hupper⟩
  have hlow : 1 ≤ L := by
    have hi : 1 ≤ f 2 := by norm_num [f]; exact h₂
    exact hi.trans (le_csSup hb ⟨2, Set.self_mem_Ici, rfl⟩)
  refine ⟨hlow, csSup_le hne hupper, ?_⟩
  have hf : Tendsto f atTop (𝓝 L) := by
    refine tendsto_order.mpr ⟨fun b hb' => ?_, fun b hb' => ?_⟩
    · obtain ⟨_, ⟨d, hd, rfl⟩, hd'⟩ := exists_lt_of_lt_csSup hne hb'
      filter_upwards [eventually_ge_atTop d] with i hi
      exact hd'.trans_le (scaled_monotone D hstep hd (show i ∈ Set.Ici 2 from le_trans hd hi) hi)
    · filter_upwards [eventually_ge_atTop 2] with d hd
      exact lt_of_le_of_lt (le_csSup hb ⟨d, hd, rfl⟩) hb'
  have hn : Tendsto (fun d : ℕ => (d : ℝ) - 1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b + 1))] with i hi
    change b + 1 ≤ (i : ℝ) at hi
    linarith
  have hd : Tendsto D atTop (𝓝 0) := by
    refine (hf.div_atTop hn).congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with d hd
    have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact mul_div_cancel_left₀ _ (by linarith : (d : ℝ) - 1 ≠ 0)
  have h := hf.add hd
  rw [add_zero] at h
  exact h.congr' (Eventually.of_forall fun d => by dsimp [f]; ring)

end Dimension

end E17
