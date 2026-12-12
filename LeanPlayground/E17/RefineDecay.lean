module

public import LeanPlayground.E17.RefineExpansion
public import LeanPlayground.E17.RefineApprox
public import LeanPlayground.E17.RefineSquaring

/-!
# Uniform exponential decay on inputs of small product overlap

Choose the number of replicas first. The cost of the symmetric expansion
is polynomial in this number. The product overlap saves a fixed factor
per replica, so 1025 suffice. Importantly the finite number of sweeps
needed for the expansion is chosen before the input length.
-/
@[expose] public noncomputable section
namespace E17.Refine
open Matrix

private theorem extract_root {t : ℝ} (ht : 0 < t) (ht' : t < 1) (a : ℕ) (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ b ^ a = t := by
  have ha' : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
  refine ⟨Real.exp (Real.log t / a), Real.exp_pos _,
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (Real.log_neg ht ht') ha'), ?_⟩
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ ha'.ne', Real.exp_log ht]

theorem decay_mixer_at (m k : ℕ) (h : ∑ p, ‖err m k p‖ ≤ 1) :
    ∀ {n : ℕ} (v : word 3 n → ℂ), sqLen v = 1 → small v →
      (test (mixer m) v) ^ (2 * 2^k : ℕ) ≤
        ((((m:ℝ)+2)^6+1) * (17/18:ℝ)^(m+1))^n := by
  obtain ⟨I, fin, w, u, z, hu, hz, hw, he⟩ := approx_at m k h
  intro n v hv hs
  have h := expansion_bound _ w u z hu hz he v hv hs
  rw [show Fintype.card (Rep m) = m+1 by simp [Rep]] at h
  exact (square_test _ v hv k).trans (h.trans (pow_le_pow_left₀ (mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_right hw (by positivity)) n))

private theorem decay_mixer (m : ℕ) :
    ∃ k : ℕ, ∀ {n : ℕ} (v : word 3 n → ℂ), sqLen v = 1 → small v →
      (test (mixer m) v) ^ (2 * 2^k : ℕ) ≤
        ((((m:ℝ)+2)^6+1) * (17/18:ℝ)^(m+1))^n := by
  obtain ⟨k, h⟩ := err_small m
  exact ⟨k, decay_mixer_at m k h⟩

private theorem cost_lt :
    ((((2^10 : ℕ) : ℝ)+2)^6+1) * (17/18:ℝ)^((2^10:ℕ)+1) < 1 := by
  rw [show (2^10:ℕ)+1 = 25*41 by decide, pow_mul (17/18:ℝ)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by norm_num : (17/18:ℝ)^25 ≤ 1/4) 41) (by positivity))
  norm_num

theorem decay (h : ∀ {n : ℕ} (v : word 3 n → ℂ), sqLen v = 1 →
    (test pairOp v) ^ (2^10 : ℕ) ≤ test (mixer (2^10)) v) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧
      ∀ {n : ℕ} (v : word 3 n → ℂ), sqLen v = 1 → small v → test pairOp v ≤ b^n := by
  obtain ⟨k, hk⟩ := decay_mixer (2^10)
  obtain ⟨b, hb, hb', he⟩ := extract_root (by positivity) cost_lt
    ((2^10 : ℕ) * (2 * 2^k)) (by positivity)
  refine ⟨b, hb, hb', ?_⟩
  intro n v hv hs
  apply le_of_pow_le_pow_left₀ (by positivity : (2^10 : ℕ) * (2 * 2^k) ≠ 0) (by positivity)
  rw [← pow_mul b, mul_comm n, pow_mul b, he, pow_mul]
  exact (pow_le_pow_left₀ (Even.pow_nonneg (by decide : Even (2^10 : ℕ)) _)
    (h v hv) _).trans (hk v hv hs)

end E17.Refine
