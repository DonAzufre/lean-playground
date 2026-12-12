module

public import LeanPlayground.E17.SparseLower
public import LeanPlayground.E17.SparseSample
public import LeanPlayground.E17.SparseUpper

/-!
# The exact fixed-length rate of row-sparse separable operations

At every rate below the threshold the sampler produces a complete channel
whose distance from the Bell projector vanishes exponentially. The entrywise
converse applies to all channels in the class. Reindexing the finite family
of Kraus operators gives the same lower bound for general separable channels
on qutrit pairs.
-/

@[expose] public noncomputable section
namespace E17

open Filter Matrix
open scoped Kronecker

private theorem sparse_base {d : ℕ} (hd : 2 ≤ d) : 1 < (d : ℝ) / (d - 1) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact (one_lt_div (by linarith : 0 < (d : ℝ) - 1)).mpr (by linarith)

/-- The sampler achieves each nonnegative rate strictly below the threshold
with the prescribed output length for all sufficiently large blocks. -/
theorem sparse_achievable {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : 0 ≤ r)
    (hlt : r < Real.log ((d : ℝ) / (d - 1)) / Real.log 2) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, sparseBlock d n ⌊r * n⌋₊ δ := by
  let b := (d : ℝ) / (d - 1)
  have hb : 0 < b := zero_lt_one.trans (sparse_base hd)
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hg : r * Real.log 2 - Real.log b < 0 := sub_neg.mpr ((lt_div_iff₀ h₂).mp hlt)
  have ht := Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hg)
  filter_upwards [ht.eventually (gt_mem_nhds (by positivity : 0 < (δ / 2) ^ 2))] with n hn
  let k := ⌊r * n⌋₊
  have hk : (k : ℝ) ≤ r * n := Nat.floor_le (by positivity)
  have he : 2 * Real.sqrt ((2 : ℝ) ^ k / b ^ n) ≤ δ := by
    rw [mul_comm, ← le_div_iff₀ (by norm_num : (0 : ℝ) < 2), Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    change Real.exp ((r * Real.log 2 - Real.log b) * n) < _ at hn
    apply le_trans _ hn.le
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    linarith only [mul_le_mul_of_nonneg_right hk h₂.le]
  obtain ⟨S⟩ := sample_one d hd (Out k)
  obtain ⟨I, fin, A, B, ht, ha, hb, hc⟩ := sparse_of_sample hd n k S
  exact ⟨I, fin, A, B, ht, ha, hb, fun M h h' => (hc M h h').trans he⟩

private theorem sparse_converse {d : ℕ} (hd : 2 ≤ d) {r : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, sparseBlock d n ⌊r * n⌋₊ δ) :
    r ≤ Real.log ((d : ℝ) / (d - 1)) / Real.log 2 := by
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [le_div_iff₀ h₂]
  by_contra! hlt
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hlt)
  obtain ⟨n, hn, hok⟩ := ((ht.eventually (eventually_gt_atTop (2 * Real.log 2))).and
    (h (1 / 2) (by norm_num))).exists
  have hpow := sparse_bound hd hok
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← div_eq_mul_one_div] at hpow
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_div (by positivity) (by norm_num), Real.log_pow, Real.log_pow] at hlog
  linarith only [hn, hlog, mul_lt_mul_of_pos_right (Nat.sub_one_lt_floor (r * n)) h₂]

/-- Exact fixed-length rate for row-sparse separable channels, for all
input dimensions at least two. -/
theorem sparse_rate {d : ℕ} (hd : 2 ≤ d) :
    fixedRate (sparseBlock d) = Real.log ((d : ℝ) / (d - 1)) / Real.log 2 := by
  let S := insert (0 : ℝ) {r : ℝ | 0 ≤ r ∧ ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop, sparseBlock d n ⌊r * n⌋₊ δ}
  have hu : ∀ r ∈ S, r ≤ Real.log ((d : ℝ) / (d - 1)) / Real.log 2 := by
    rintro r (rfl | ⟨_, hr⟩)
    · exact div_nonneg (Real.log_pos (sparse_base hd)).le (Real.log_nonneg (by norm_num))
    exact sparse_converse hd hr
  have hb : BddAbove S := ⟨_, hu⟩
  have h₀ : 0 ∈ S := Set.mem_insert _ _
  refine le_antisymm (csSup_le ⟨0, h₀⟩ hu) ?_
  by_contra! hlt
  obtain ⟨r, hr, hr'⟩ := exists_between hlt
  have hpos := (le_csSup hb h₀).trans hr.le
  exact hr.not_ge (le_csSup hb (Set.mem_insert_of_mem _ ⟨hpos, sparse_achievable hd hpos hr'⟩))

/-- Reindex the finite Kraus outcomes by an initial segment of the naturals. -/
theorem sparseBlock.to_sep {n k : ℕ} {δ : ℝ} (h : sparseBlock 3 n k δ) : sepBlock n k δ := by
  obtain ⟨I, _, A, B, ht, _, _, hc⟩ := h
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, A ∘ e, B ∘ e, ?_, ?_⟩
  · unfold ProductTP
    exact (e.sum_comp fun i => (A i ⊗ₖ B i)ᴴ * (A i ⊗ₖ B i)).trans ht
  · rw [show (∑ i, act ((A ∘ e) i) ((B ∘ e) i) (copies 3 n)) = _ from
      e.sum_comp fun i => act (A i) (B i) (copies 3 n)]
    exact hc

private theorem sep_bounded :
    BddAbove (insert 0 {r : ℝ | 0 ≤ r ∧ ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n : ℕ in atTop, sepBlock n ⌊r * n⌋₊ δ}) := by
  let u := (3 * Real.log 3 - Real.log 4) / (4 * Real.log 2)
  refine ⟨max 0 u, ?_⟩
  rintro r (rfl | ⟨_, hr⟩)
  · exact le_max_left _ _
  by_contra! hlt
  obtain ⟨x, hx, hx'⟩ := exists_between hlt
  have h : Achievable budgetBlock x := by
    refine ⟨(le_max_left _ _).trans hx.le, fun δ hδ => ?_⟩
    have ht := tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hx')
    filter_upwards [ht.eventually (eventually_ge_atTop 1), hr δ hδ] with n hn hok
    refine ⟨⌊r * n⌋₊, ?_, sep_budget _ _ _ hok⟩
    linarith only [hn, Nat.sub_one_lt_floor (r * n)]
  have hupper := budget_upper h (p := 3) (by decide) (by norm_num) third_estimate
  apply hx.not_ge
  apply le_trans _ (le_max_right _ _)
  norm_num at hupper
  exact hupper

/-- General separable operations include all the row-sparse channels. -/
theorem sep_lower : Real.log (3 / 2) / Real.log 2 ≤ fixedRate sepBlock := by
  have h : fixedRate (sparseBlock 3) ≤ fixedRate sepBlock := by
    apply csSup_le_csSup sep_bounded ⟨0, Set.mem_insert _ _⟩
    apply Set.insert_subset_insert
    rintro r ⟨hr, h⟩
    refine ⟨hr, fun δ hδ => ?_⟩
    filter_upwards [h δ hδ] with n hn
    exact hn.to_sep
  rw [sparse_rate (by decide : 2 ≤ 3)] at h
  norm_num at h
  exact h

theorem sep_lower_strict : (1 : ℝ) / 2 < Real.log (3 / 2) / Real.log 2 := by
  have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) < (3 / 2) ^ 2)
  rw [Real.log_pow, Nat.cast_ofNat] at h
  rw [lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  linarith

theorem half_lt_sep : 1 / 2 < fixedRate sepBlock := sep_lower_strict.trans_le sep_lower

end E17
