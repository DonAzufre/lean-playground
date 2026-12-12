module

public import LeanPlayground.A36.HalfRank.Schwarz
public import LeanPlayground.A36.HalfRank.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Two rounds of extrapolation followed by coefficient recovery

The first grid gives a modest bound on the second grid. If the values
there avoid a specified interval of magnitudes, they satisfy a stronger
bound. The second grid has enough nodes for another extrapolation to
absorb the cost of Vandermonde inversion.
-/

@[expose] public section

namespace A36.HalfRank

open Finset Filter Real

private theorem outer_circle {d A N : ℕ} (hd : 4 ≤ d) {K R : ℝ}
    {ι : Type} [Fintype ι] (ν b : ι → ℂ) (hι : Fintype.card ι = (A * N) ^ d)
    (hν : ∀ i, ‖ν i‖ ≤ R * N) (hb : ∀ i, ‖b i‖ ≤ exp (K * (N : ℝ) ^ d))
    (z : ℂ) (hz : ‖z‖ = (N : ℝ) ^ (d - 1)) :
    ‖∑ i, b i * Complex.exp (ν i * z)‖ ≤ exp (((A : ℝ) ^ d + (K + R)) * (N : ℝ) ^ d) := by
  have hterm (i : ι) : ‖b i * Complex.exp (ν i * z)‖ ≤ exp ((K + R) * (N : ℝ) ^ d) := by
    rw [norm_mul, Complex.norm_exp, add_mul, exp_add]
    refine mul_le_mul (hb i) (exp_le_exp.mpr ?_) (exp_pos _).le (exp_pos _).le
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, hz, ← show d - 1 + 1 = d by omega, pow_succ' _ (d - 1), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hν i) (by positivity)
  refine (norm_sum_le_of_le univ (fun i _ => hterm i)).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, hι, Nat.cast_pow, Nat.cast_mul, mul_pow,
    add_mul ((A : ℝ) ^ d), exp_add]
  exact mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right zero_le_one)
    (add_one_le_exp _)) (exp_pos _).le

/-- Uniformly for all three grids and all coefficients at sufficiently
large scales, the gap condition on the large grid and smallness on the
first grid force smallness of every coefficient. -/
theorem propagation (d A S : ℕ) (hd : 4 ≤ d) (hA : 1 ≤ A) (hS : 1 ≤ S)
    (hAS : (2 * d + 2 : ℝ) * (A : ℝ) ^ d + 1 ≤ (S : ℝ) ^ d / 2)
    (C : ℝ) (hC : (3 * d + 4 : ℝ) * (S : ℝ) ^ d ≤ C) (R δ K : ℝ)
    (hR : 0 < R) (hδ : 0 < δ) (hK : 0 < K) :
    ∀ᶠ N : ℕ in atTop, ∀ {ι μ σ : Type} [Fintype ι] [Fintype μ] [Fintype σ]
      (ν b : ι → ℂ) (u : μ → ℂ) (v : σ → ℂ),
      Fintype.card ι = (A * N) ^ d → Fintype.card μ = N ^ d → Fintype.card σ = (S * N) ^ d →
      (∀ i, ‖ν i‖ ≤ R * N) →
      (∀ i j, i ≠ j → δ / (N : ℝ) ^ (d - 1) ≤ ‖ν i - ν j‖) →
      (∀ i, ‖u i‖ ≤ R * N) →
      (∀ i j, i ≠ j → δ / (N : ℝ) ^ (d - 1) ≤ ‖u i - u j‖) →
      (∀ i, ‖v i‖ ≤ R * N) →
      (∀ i j, i ≠ j → δ / (N : ℝ) ^ (d - 1) ≤ ‖v i - v j‖) →
      (∀ i, ‖b i‖ ≤ exp (K * (N : ℝ) ^ d)) →
      (∀ j, ‖∑ i, b i * Complex.exp (ν i * u j)‖ ≤ exp (-C * ((N : ℝ) ^ d * log N))) →
      (∀ j, ‖∑ i, b i * Complex.exp (ν i * v j)‖ ≤ exp (-(1/2) * ((N : ℝ) ^ d * log N)) →
        ‖∑ i, b i * Complex.exp (ν i * v j)‖ ≤ exp (-C * ((N : ℝ) ^ d * log N))) →
      ∀ i, ‖b i‖ ≤ exp (-(1/2) * ((N : ℝ) ^ d * log N)) := by
  let K' := (A : ℝ) ^ d + (K + R)
  have hK' : 0 < K' := by unfold K'; positivity
  have hC' : (3 * d + 4 : ℝ) * (1 : ℝ) ^ d ≤ C :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one
      (show 1 ≤ (S : ℝ) by exact_mod_cast hS) d) (by positivity)).trans hC
  filter_upwards [schwarz_eventually d 1 hd le_rfl R δ K' C hR hδ hK' (by simpa using hC'),
    schwarz_eventually d S hd hS R δ K' C hR hδ hK' hC,
    vandermonde_eventually d A hd hA R δ hR hδ,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / R),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ)] with N hfirst hsecond hinv hscale hN
  intro ι μ σ _ _ _ ν b u v hι hμ hσ hν hνsep hu husep hv hvsep hb hsmall hgap i
  let f := fun z : ℂ => ∑ i, b i * Complex.exp (ν i * z)
  have hf : Differentiable ℂ f := Differentiable.fun_sum (A := fun i z =>
    b i * Complex.exp (ν i * z)) fun i _ => (((differentiable_id.const_mul (ν i)).cexp).const_mul _)
  have hbig := outer_circle hd ν b hι hν hb
  have h₁ := hfirst u f (by simpa using hμ) hf hu husep hsmall hbig
  have hvsmall (j : σ) : ‖f (v j)‖ ≤ exp (-C * ((N : ℝ) ^ d * log N)) :=
    hgap j (by simpa only [Nat.cast_one, one_pow] using h₁ (v j) (hv j))
  have h₂ := hsecond v f hσ hf hv hvsep hvsmall hbig
  have hunit : 1 ≤ R * N := by rw [mul_comm]; exact (div_le_iff₀ hR).mp hscale
  refine (hinv ν b hι hν hνsep _ (exp_pos _).le
    (fun z hz => h₂ z (hz.trans hunit)) i).trans ?_
  rw [← exp_add, exp_le_exp, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by positivity) (log_nonneg hN))

end A36.HalfRank
