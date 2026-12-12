module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Ring

/-!
# Recovering a coefficient of a finite exponential sum

Each operator `d/dz - μ` removes the frequency `μ`. Applying Cauchy's estimate
on a circle of radius `1/L` at each step bounds the cost of these operators
without expanding their product or estimating high derivatives.
-/

@[expose] public section

namespace A36.HalfRank

open Finset Metric

variable {ι : Type*} [Fintype ι]

private theorem remove_frequency (ν b : ι → ℂ) (μ : ℂ) {A L r R : ℝ}
    (hL : 0 < L) (hR : ‖μ‖ ≤ R)
    (h : ∀ z : ℂ, ‖z‖ ≤ r + 1 / L → ‖∑ i, b i * Complex.exp (ν i * z)‖ ≤ A)
    (z : ℂ) (hz : ‖z‖ ≤ r) :
    ‖∑ i, b i * (ν i - μ) * Complex.exp (ν i * z)‖ ≤ A * (L + R) := by
  let f : ℂ → ℂ := fun w => ∑ i, b i * Complex.exp (ν i * w)
  have hd (w : ℂ) : HasDerivAt f
      (∑ i, b i * (Complex.exp (ν i * w) * (ν i * 1))) w :=
    HasDerivAt.fun_sum (A := fun i y => b i * Complex.exp (ν i * y))
      fun i _ => (((hasDerivAt_id' w).const_mul (ν i)).cexp).const_mul (b i)
  have hf : Differentiable ℂ f := fun w => (hd w).differentiableAt
  have hc : ‖deriv f z‖ ≤ A / (1 / L) := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (one_div_pos.mpr hL)
      hf.diffContOnCl
    intro w hw
    apply h
    refine (norm_le_norm_sub_add w z).trans ?_
    rw [mem_sphere_iff_norm.mp hw, add_comm]
    exact add_le_add_left hz _
  have he : ∑ i, b i * (ν i - μ) * Complex.exp (ν i * z) = deriv f z - μ * f z := by
    rw [(hd z).deriv]
    unfold f
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, mul_add, mul_comm A R]
  rw [div_div_eq_mul_div, div_one] at hc
  exact add_le_add hc (mul_le_mul hR (h _ (hz.trans (le_add_of_nonneg_right
    (one_div_pos.mpr hL).le))) (norm_nonneg _) ((norm_nonneg _).trans hR))

private theorem eliminate (ν : ι → ℂ) {L R δ : ℝ}
    (hL : 0 < L) (hR : 0 ≤ R) (hδ : 0 < δ)
    (hν : ∀ i, ‖ν i‖ ≤ R) (hsep : ∀ i j, i ≠ j → δ ≤ ‖ν i - ν j‖)
    (i : ι) (s : Finset ι) (hi : i ∉ s) (b : ι → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hs : ∀ j, j ≠ i → j ∉ s → b j = 0)
    (h : ∀ z : ℂ, ‖z‖ ≤ (s.card : ℝ) / L → ‖∑ j, b j * Complex.exp (ν j * z)‖ ≤ A) :
    ‖b i‖ ≤ A * ((L + R) / δ) ^ s.card := by
  classical
  induction s using Finset.induction_on generalizing b A with
  | empty =>
    have h0 := h 0 (by simp)
    simpa [sum_eq_single_of_mem i (mem_univ i)
      (fun j _ hj => hs j hj (notMem_empty _))] using h0
  | @insert j s hj ih =>
    rw [mem_insert, not_or] at hi
    rw [card_insert_of_notMem hj] at h ⊢
    simp only [Nat.cast_add, Nat.cast_one, add_div] at h
    have hs' (k : ι) (hki : k ≠ i) (hks : k ∉ s) : b k * (ν k - ν j) = 0 := by
      by_cases hkj : k = j
      · simp [hkj]
      · rw [hs k hki (by simp [hkj, hks]), zero_mul]
    have hb := ih hi.2 _ (mul_nonneg hA (add_nonneg hL.le hR)) hs'
      (remove_frequency ν b (ν j) hL (hν j) h)
    rw [norm_mul] at hb
    rw [pow_succ, ← mul_assoc, ← mul_div_assoc, le_div_iff₀ hδ]
    exact (mul_le_mul_of_nonneg_left (hsep i j hi.1) (norm_nonneg _)).trans
      (hb.trans_eq (by ring))

/-- Quantitative Vandermonde inversion for separated complex frequencies.
A uniform bound on the unit disk controls every individual coefficient. -/
theorem vandermonde (ν b : ι → ℂ) {A R δ : ℝ}
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hδ : 0 < δ)
    (hν : ∀ i, ‖ν i‖ ≤ R) (hsep : ∀ i j, i ≠ j → δ ≤ ‖ν i - ν j‖)
    (h : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖∑ i, b i * Complex.exp (ν i * z)‖ ≤ A) (i : ι) :
    ‖b i‖ ≤ A * (((Fintype.card ι : ℝ) + R) / δ) ^ (Fintype.card ι - 1) := by
  classical
  have hL : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  let s := univ.erase i
  have hs : s.card = Fintype.card ι - 1 := card_erase_of_mem (mem_univ i)
  rw [← hs]
  apply eliminate ν hL hR hδ hν hsep i s (notMem_erase _ _) b hA
  · intro j hj hj'
    exact (hj' (mem_erase.mpr ⟨hj, mem_univ _⟩)).elim
  · intro z hz
    apply h z
    refine hz.trans ((div_le_one hL).mpr ?_)
    exact_mod_cast card_le_univ s

open Filter

/-- For a grid of `(A*N)^d` frequencies, absorb the inversion cost into
an exponential in `N^d log N`. The threshold is independent of the frequency
set, its coefficients, and the bound on the unit disk. -/
theorem vandermonde_eventually (d A : ℕ) (hd : 4 ≤ d) (hA : 1 ≤ A)
    (R δ : ℝ) (hR : 0 < R) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ {ι : Type} [Fintype ι] (ν b : ι → ℂ),
      Fintype.card ι = (A*N)^d →
      (∀ i, ‖ν i‖ ≤ R * N) →
      (∀ i j, i ≠ j → δ / (N:ℝ)^(d-1) ≤ ‖ν i - ν j‖) →
      ∀ L : ℝ, 0 ≤ L →
        (∀ z : ℂ, ‖z‖ ≤ 1 → ‖∑ i, b i * Complex.exp (ν i * z)‖ ≤ L) →
        ∀ i, ‖b i‖ ≤ L * Real.exp (((2*d+2:ℝ)*(A:ℝ)^d)*((N:ℝ)^d * Real.log N)) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
      ((1 + R) * (A:ℝ)^d / δ), tendsto_natCast_atTop_atTop.eventually_ge_atTop (1:ℝ)]
    with N hscale hn
  intro ι _ ν b hcard hν hsep L hL h i
  have hn' : 0 < (N:ℝ) := zero_lt_one.trans_le hn
  have hcost := vandermonde ν b hL (mul_nonneg hR.le hn'.le)
    (div_pos hδ (pow_pos hn' (d-1))) hν hsep h i
  rw [hcard, Nat.cast_pow, Nat.cast_mul, mul_pow] at hcost
  refine hcost.trans (mul_le_mul_of_nonneg_left ?_ hL)
  have hnA : (N:ℝ) ≤ (A:ℝ)^d * (N:ℝ)^d :=
    (le_self_pow₀ hn (show d ≠ 0 by omega)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by exact_mod_cast hA)))
  have hbase : ((A:ℝ)^d * (N:ℝ)^d + R * N) / (δ / (N:ℝ)^(d-1)) ≤ (N:ℝ)^(2*d+2) := by
    calc
      _ ≤ ((A:ℝ)^d * (N:ℝ)^d + R * ((A:ℝ)^d * (N:ℝ)^d)) / (δ / (N:ℝ)^(d-1)) :=
        div_le_div_of_nonneg_right (add_le_add_right
          (mul_le_mul_of_nonneg_left hnA hR.le) _) (by positivity)
      _ = ((1 + R) * (A:ℝ)^d / δ) * ((N:ℝ)^d * (N:ℝ)^(d-1)) := by
        rw [div_div_eq_mul_div, div_mul_eq_mul_div]
        ring
      _ ≤ (N:ℝ) * ((N:ℝ)^d * (N:ℝ)^(d-1)) :=
        mul_le_mul_of_nonneg_right hscale (by positivity)
      _ ≤ (N:ℝ)^(2*d+2) := by
        rw [← pow_add, ← pow_succ']
        exact pow_le_pow_right₀ hn (by omega)
  calc
    _ ≤ ((N:ℝ)^(2*d+2)) ^ ((A*N)^d-1) := pow_le_pow_left₀ (by positivity) hbase _
    _ ≤ ((N:ℝ)^(2*d+2)) ^ ((A*N)^d) :=
      pow_le_pow_right₀ (one_le_pow₀ hn) (Nat.sub_le _ _)
    _ = _ := by
      rw [show ((2*d+2:ℝ)*(A:ℝ)^d)*((N:ℝ)^d * Real.log N) =
          ((↑((A*N)^d) : ℝ) * ((↑(2*d+2 : ℕ) : ℝ) * Real.log N)) by
            push_cast
            ring, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hn']

end A36.HalfRank
