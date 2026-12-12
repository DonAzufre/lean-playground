module

public import LeanPlayground.E17.MergeFilter
public import LeanPlayground.E17.MergeEffect

/-!
# Stability of a continuation under a change of diagonal filter

Fix the continuation for each ideal branch, then apply the same operation
to the corresponding actual branch. Completing the square bounds the loss
by a weighted sum of squared errors in the filter amplitudes.
-/

@[expose] public noncomputable section
namespace E17.Merge

open Matrix
open scoped ComplexOrder

variable {H : Type} [Fintype H] [DecidableEq H] {R : Bi H}

private theorem perturbation (hr : R.PosSemidef) {E : Bi H}
    (he : E.PosSemidef) (hc : (1 - E).PosSemidef)
    (u v : H × H → ℝ) {η : ℝ} (hη : 0 < η) :
    (1-η) * (E * filtered R v).trace.re - (∑ x, (R x x).re * (u x - v x)^2) / η ≤
      (E * filtered R u).trace.re := by
  have eq : η • filtered R u - (η*(1-η)) • filtered R v + filtered R (u-v) =
      filtered R (u - (1-η) • v) + η • filtered R (u-v) := by
    ext x y
    simp only [filtered, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Complex.real_smul, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    push_cast
    ring
  have hp := (filtered_psd hr (u - (1-η) • v)).add ((filtered_psd hr (u-v)).smul hη.le)
  rw [← eq] at hp
  have hpos := (Complex.nonneg_iff.mp (test_nonneg he hp)).1
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_smul, Complex.add_re, Complex.sub_re, Complex.smul_re, smul_eq_mul] at hpos
  have hub := test_le_trace hc (filtered_psd hr (u-v))
  simp only [trace_filtered, Pi.sub_apply] at hub
  rw [sub_le_comm, le_div_iff₀ hη]
  linarith only [hpos, hub]

private theorem robust_branch {k : ℕ} {s : ℝ} (hr : R.PosSemidef)
    (u v : H × H → ℝ) (h : Score k (filtered R v) s) {η : ℝ} (hη : 0 < η) :
    ∃ t, Score k (filtered R u) t ∧
      (1-η) * s - (2:ℝ)^k/η * (∑ x, (R x x).re * (u x - v x)^2) ≤ t := by
  obtain ⟨E, he, hc, rfl, ht⟩ := effect h
  refine ⟨_, ht (filtered R u), ?_⟩
  rw [mul_left_comm, div_mul_eq_mul_div, mul_div_assoc, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (perturbation hr he hc u v hη) (by positivity)

/-- For any family of ideal continuations, the perturbed branches admit
continuations whose total loss depends only on the input diagonal. -/
theorem robust {L : Type} [Fintype L] {k : ℕ} (hr : R.PosSemidef) {s : L → ℝ}
    (U V : L → H × H → ℝ) (h : ∀ l, Score k (filtered R (V l)) (s l))
    {η : ℝ} (hη : 0 < η) (_hη' : η ≤ 1) :
    ∃ t : L → ℝ, (∀ l, Score k (filtered R (U l)) (t l)) ∧
      (1-η)*(∑ l, s l) - (2:ℝ)^k/η * (∑ x, (R x x).re * (∑ l, (U l x - V l x)^2)) ≤
        ∑ l, t l := by
  choose t ht hb using fun l => robust_branch hr (U l) (V l) (h l) hη
  refine ⟨t, ht, ?_⟩
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun l _ => hb l)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm] at hs
  simpa only [Finset.mul_sum] using hs

end E17.Merge
