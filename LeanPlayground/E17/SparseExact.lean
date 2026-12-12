module

public import LeanPlayground.E17.SparseHash
public import LeanPlayground.E17.SparseDesignOne
public import LeanPlayground.E17.SparseDesignPower
public import LeanPlayground.E17.SparseNoCollision
public import LeanPlayground.E17.SparseExactPack
public import LeanPlayground.E17.ProductPack

/-!
# Zero-error distillation by row-sparse separable operations

There are 2^k−1 nonzero differences to separate. The union bound costs
at most half the code mass, and the factor two from conditioning is
absorbed by the off-diagonal load bound. This construction specifies
a complete product family and makes no LOCC implementation assumption.
-/
@[expose] public noncomputable section
namespace E17
open Filter

variable {d n k : ℕ}

theorem sparse_exact (hd : 2 ≤ d) (h : 2 * ((2:ℝ)^k-1) ≤ ((d:ℝ)/(d-1))^n) :
    sparseBlock d n k 0 := by
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by linarith
  have hp' : 0 < (d:ℝ)-1 := by linarith
  have hv : 0 < volume d n := pow_pos (mul_pos hp hp') _
  obtain ⟨T,ft,Δ,ht,hΔ,⟨B⟩⟩ := binary_hash hd k
  obtain ⟨A⟩ := design_one hd hΔ B
  obtain ⟨D⟩ := design_power hd A n
  have ht' : (Fintype.card T:ℝ) + 1 = 2^k := by exact_mod_cast ht
  have hq : (Fintype.card T:ℝ) * (1 - (d:ℝ)⁻¹)^n ≤ 1/2 := by
    rw [show 1-(d:ℝ)⁻¹ = ((d:ℝ)/(d-1))⁻¹ by field_simp, inv_pow, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [ht',h]
  obtain ⟨S,hz⟩ := D.condition hΔ hq (by positivity)
  have hb : ((Fintype.card (Out k):ℝ)-1) * (2 * (((d:ℝ)^2)^n)⁻¹) ≤ (volume d n)⁻¹ := by
    simp only [Out,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
    rw [← mul_assoc, mul_comm _ 2, ← div_eq_mul_inv, div_le_iff₀ (by positivity),
      inv_mul_eq_div, volume, ← div_pow, show (d:ℝ)^2/(d*(d-1)) = (d:ℝ)/(d-1) by field_simp]
    exact h
  exact S.exact hz (inv_pos.mpr hv) (by positivity) hb (copies_state hd n).1 (copies_state hd n).2

/-- For one output pair the sufficient and necessary conditions coincide. -/
theorem sparse_one_iff (hd : 2 ≤ d) :
    sparseBlock d n 1 0 ↔ 2 ≤ ((d:ℝ)/(d-1))^n := by
  constructor
  · intro h
    simpa using sparse_bound hd h
  · intro h
    exact sparse_exact hd (by norm_num; exact h)

theorem product_one_iff (hd : 2 ≤ d) :
    ProductRows.ProductBlock d n 1 0 ↔ 2 ≤ ((d:ℝ)/(d-1))^n := by
  exact ⟨fun h => by simpa using h.bound hd, fun h => ((sparse_one_iff hd).mpr h).to_product⟩

theorem qutrit_two_exact : sepBlock 2 1 0 :=
  ((sparse_one_iff (by decide : 2 ≤ 3)).mpr (by norm_num)).to_sep

/-- All long enough blocks admit exact preparation at any strictly lower rate. -/
theorem sparse_zero_achievable (hd : 2 ≤ d) {r : ℝ} (hr : 0 ≤ r)
    (hlt : r < Real.log ((d:ℝ)/(d-1)) / Real.log 2) :
    ∀ᶠ n : ℕ in atTop, sparseBlock d n ⌊r*n⌋₊ 0 := by
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < (d:ℝ)-1 := by linarith
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hdiff := sub_pos.mpr ((lt_div_iff₀ h₂).mp hlt)
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop hdiff
  filter_upwards [ht.eventually (eventually_ge_atTop (Real.log 2))] with n hn
  apply sparse_exact hd
  apply le_trans (b := 2 * (2:ℝ)^⌊r*n⌋₊) (by linarith)
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
  linarith only [hn, mul_le_mul_of_nonneg_right (Nat.floor_le (show 0 ≤ r*(n:ℝ) by positivity)) h₂.le]

end E17
