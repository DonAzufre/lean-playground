module

public import LeanPlayground.A36.Levi.LogJet
public import LeanPlayground.A36.Levi.Invariance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The quadratic test for a logarithmic height

A local minimum of a quadratic in log moduli, with a log-polynomial
barrier, imposes a positive semidefinite inequality on the logarithmic
velocities. The linear terms and the barrier have zero trace.
-/

@[expose] public noncomputable section

namespace A36.Levi

open Filter Topology MvPolynomial Finset

variable {ι : Type} [Fintype ι] {r : ℕ}

def height (R : ℝ) (x : ι → ℂ) (i : ι) : ℝ := Real.log ‖x i‖ / R

def quad (A B : ι → ι → ℝ) (u : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j * (u i-u j)^2 + B i j * (u i-u j))

def form (A : ι → ι → ℝ) (a : ι → ℂ) : ℝ :=
  ∑ i, ∑ j, A i j * ‖a i-a j‖^2

theorem quad_continuous (A B : ι → ι → ℝ) : Continuous (quad A B) := by
  unfold quad
  fun_prop

theorem form_continuous (A : ι → ι → ℝ) : Continuous (form A) := by
  unfold form
  fun_prop

def cost (A B : ι → ι → ℝ) (D : MvPolynomial ι Coeff) (R T : ℝ) (x : ι → ℂ) : ℝ :=
  T * quad A B (height R x) + (-1) * Real.log ‖aeval x D‖

private theorem quad_trace {γ η : ℝ → ι → ℂ} {x : ι → ℂ}
    {V : Fin r → ι → MvPolynomial ι Coeff} {c : Fin r → ℂ}
    (hγ : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt γ (vel V c (γ t)) t)
    (hη : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt η (vel V (fun i => Complex.I*c i) (η t)) t)
    (h0 : γ 0 = x) (h1 : η 0 = x) (hn : ∀ j, x j ≠ 0)
    (A B : ι → ι → ℝ) (R : ℝ) :
    Trace (fun t => quad A B (height R (γ t))) (fun t => quad A B (height R (η t)))
      (2 * (R⁻¹)^2 * form A (fun i => vel V c x i / x i)) := by
  unfold quad form
  simp only [mul_sum]
  refine Trace.sum fun i => Trace.sum fun j => ?_
  have hp := ((log_coord hγ hη h0 h1 i (hn i)).sub
    (log_coord hγ hη h0 h1 j (hn j))).scale R⁻¹
  have he : R⁻¹ * (Real.log ‖γ 0 i‖ - Real.log ‖γ 0 j‖) =
      R⁻¹ * (Real.log ‖η 0 i‖ - Real.log ‖η 0 j‖) := by rw [h0,h1]
  have ht := ((hp.square he).scale (A i j)).add (hp.trace.scale (B i j))
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,mul_zero,add_zero] at ht
  have ed (a b : ℝ) : a/R - b/R = R⁻¹ * (a-b) := by rw [← sub_div, div_eq_inv_mul]
  simp only [height, ed, mul_pow]
  convert ht using 1
  ring

/-- The local minimum is relative to the algebraic locus. -/
theorem quadratic_test {z x : ι → ℂ} (hx : x ∈ locus z) (hn : ∀ j, x j ≠ 0)
    (V : Fin r → ι → MvPolynomial ι Coeff)
    (hV : ∀ i P, P ∈ ideal z → (∑ j, V i j * pderiv j P) ∈ ideal z)
    (D : MvPolynomial ι Coeff) (hD : aeval x D ≠ 0)
    (A B : ι → ι → ℝ) {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (hm : ∀ᶠ y in 𝓝 x, y ∈ locus z → cost A B D R T x ≤ cost A B D R T y)
    (c : Fin r → ℂ) : 0 ≤ form A (fun i => vel V c x i / x i) := by
  obtain ⟨γ,h₀,hγ⟩ := flow_locus V c hV hx
  obtain ⟨η,h₁,hη⟩ := flow_locus V (fun i => Complex.I*c i) hV hx
  have H := ((quad_trace (hγ.mono fun _ h => h.1) (hη.mono fun _ h => h.1) h₀ h₁ hn A B R).scale T).add
    ((log_harmonic (hγ.mono fun _ h => h.1) (hη.mono fun _ h => h.1) h₀ h₁ D hD).trace.scale (-1))
  have local_min (p : ℝ → ι → ℂ) (hp : p 0 = x) (hc : ContinuousAt p 0)
      (hl : ∀ᶠ t in 𝓝 (0:ℝ), p t ∈ locus z) :
      IsLocalMin (fun t => cost A B D R T (p t)) 0 := by
    have hy : Tendsto p (𝓝 0) (𝓝 x) := hp ▸ hc.tendsto
    change ∀ᶠ t in 𝓝 (0:ℝ), cost A B D R T (p 0) ≤ cost A B D R T (p t)
    rw [hp]
    exact hl.mp (hy.eventually hm)
  have he := H.nonneg (local_min γ h₀ hγ.self_of_nhds.1.continuousAt (hγ.mono fun _ h => h.2))
    (local_min η h₁ hη.self_of_nhds.1.continuousAt (hη.mono fun _ h => h.2))
  rw [mul_zero, add_zero, ← mul_assoc] at he
  exact nonneg_of_mul_nonneg_right he (by positivity)

end A36.Levi
