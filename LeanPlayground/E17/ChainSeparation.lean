module

public import LeanPlayground.E17.MergeChainRate
public import LeanPlayground.E17.SparseRate

/-!
# A uniform gap between two approaches to the rate

A compression chain starts with one ebit at d = 2. Even an optimal
choice of dimensions and signals within this recurrence cannot meet a
converse valid for all row-sparse separable operations. The rows need
not come from an LOCC tree.
-/

@[expose] public noncomputable section
namespace E17
open Filter
open scoped Topology

private theorem sparse_log_lower {m : ℝ} (hm : 3 ≤ m) :
    1.23 < m * (Real.log ((m+1)/m) / Real.log 2) := by
  have hp : 0 < m := by linarith
  have hz : 1/(2*m+1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h := Real.sum_range_le_log_div (by positivity) hz 1
  rw [show (1 + 1/(2*m+1))/(1 - 1/(2*m+1)) = (m+1)/m by
    have hh : 1 - 1/(2*m+1) ≠ 0 := (sub_pos.mpr hz).ne'
    field_simp
    ring] at h
  norm_num at h
  rw [← mul_div_assoc, lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))]
  have hb : 6/7 ≤ m*(2*(2*m+1)⁻¹) := by
    rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  linarith only [hb, Real.log_two_lt_d9, mul_le_mul_of_nonneg_left h hp.le]

/-- Uniform in the terminal dimension and in the length of the chain. -/
theorem chain_sparse_gap {d : ℕ} (hd : 3 ≤ d) {v : ℝ} (p : Estimate.Derives d v) :
    ((d:ℝ)-1)*v + 0.115 < ((d:ℝ)-1)*fixedRate (sparseBlock d) := by
  rw [sparse_rate (by omega : 2 ≤ d)]
  rcases hd.eq_or_lt with h|h
  · subst d
    have h₁ := p.ceiling
    have h₂ := Real.log_lt_log (by norm_num : (0:ℝ) < 2^31)
      (by norm_num : (2:ℝ)^31 < (3/2)^53)
    rw [Real.log_pow, Real.log_pow] at h₂
    have hl : (31:ℝ)/53 < Real.log (3/2)/Real.log 2 := by
      rw [lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))]
      push_cast at h₂
      linarith
    norm_num at h₁ ⊢
    linarith
  have hd' : 4 ≤ (d:ℝ) := by exact_mod_cast (show 4 ≤ d by omega)
  have hl := sparse_log_lower (m := (d:ℝ)-1) (by linarith)
  rw [sub_add_cancel] at hl
  have hu : ((d:ℝ)-1)*v < 1.114 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left p.ceiling (by linarith : 0 ≤ (d:ℝ)-1))
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
    linarith
  linarith

private theorem scaled_log {x : ℝ} (hx : 1 < x) :
    1 - 1/x ≤ (x-1)*Real.log (x/(x-1)) ∧ (x-1)*Real.log (x/(x-1)) ≤ 1 := by
  have hx' := sub_pos.mpr hx
  have hp := zero_lt_one.trans hx
  have h := Real.log_le_sub_one_of_pos (div_pos hp hx')
  have h' := Real.log_le_sub_one_of_pos (inv_pos.mpr (div_pos hp hx'))
  rw [Real.log_inv, inv_div] at h'
  constructor
  · calc
      _ = (x-1)*(1-(x-1)/x) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hx'.le
  · exact (mul_le_mul_of_nonneg_left h hx'.le).trans (by field_simp; linarith)

/-- The high-dimensional gap concerns the two methods, not LOCC versus SEP. -/
theorem chain_sparse_limit :
    Tendsto (fun d : ℕ => ((d:ℝ)-1) * fixedRate (sparseBlock d)) atTop (𝓝 (1/Real.log 2)) ∧
    sSup Estimate.chainScores + 0.329 < 1/Real.log 2 := by
  constructor
  · have ht : Tendsto (fun d : ℕ => 1/(d:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have he : Tendsto (fun d : ℕ => ((d:ℝ)-1)*Real.log ((d:ℝ)/(d-1))) atTop (𝓝 1) := by
      have hl : Tendsto (fun d : ℕ => 1-1/(d:ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1:ℝ))).sub ht
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
      · filter_upwards [eventually_gt_atTop 1] with d hd
        exact (scaled_log (by exact_mod_cast hd : 1 < (d:ℝ))).1
      · filter_upwards [eventually_gt_atTop 1] with d hd
        exact (scaled_log (by exact_mod_cast hd : 1 < (d:ℝ))).2
    apply (he.div_const (Real.log 2)).congr'
    filter_upwards [eventually_ge_atTop 2] with d hd
    simp only [sparse_rate hd, mul_div_assoc]
  · obtain ⟨_,h₁,h₂,_⟩ := Estimate.chain_bounds
    apply lt_of_lt_of_le (add_lt_add_left (h₁.trans_lt h₂) _)
    rw [le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))]
    linarith only [Real.log_two_lt_d9]

end E17
