module

public import LeanPlayground.A36.Levi.Locus
public import LeanPlayground.A36.Levi.Linear
public import LeanPlayground.A36.Levi.Flow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Local flows preserve all algebraic relations

Along the flow, the values of a finite generating family of the ideal
solve a homogeneous linear system. Its coefficients are continuous at
the initial time since they are polynomial in the trajectory. Uniqueness
gives a single neighborhood on which every relation vanishes.
-/

@[expose] public noncomputable section

namespace A36.Levi

open Finset MvPolynomial Filter Topology

variable {ι : Type} [Fintype ι] {r : ℕ}

private theorem velocity_sum {d : ℕ} (V : Fin r → ι → MvPolynomial ι Coeff)
    (c : Fin r → ℂ) (P : Fin d → MvPolynomial ι Coeff)
    (A : Fin r → Fin d → Fin d → MvPolynomial ι Coeff)
    (hA : ∀ i k, ∑ j, V i j * pderiv j (P k) = ∑ l, A i k l * P l)
    (x : ι → ℂ) (k : Fin d) :
    ∑ j, vel V c x j * aeval x (pderiv j (P k)) =
      ∑ l, (∑ i, c i * aeval x (A i k l)) * aeval x (P l) := by
  simp only [vel, sum_mul, mul_assoc]
  rw [sum_comm, sum_comm (γ := Fin d)]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, ← mul_sum]
  have he := congrArg (aeval x) (hA i k)
  simp only [map_sum, map_mul] at he
  rw [he]

/-- A trajectory starting on the algebraic locus remains on it near
time zero. The coefficients of the tangent fields may be complex. -/
theorem invariant (V : Fin r → ι → MvPolynomial ι Coeff) (c : Fin r → ℂ)
    {z : ι → ℂ} (h : ∀ i P, P ∈ ideal z → (∑ j, V i j * pderiv j P) ∈ ideal z)
    {γ : ℝ → ι → ℂ} (hx : γ 0 ∈ locus z)
    (hγ : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt γ (vel V c (γ t)) t) :
    ∀ᶠ t in 𝓝 (0:ℝ), γ t ∈ locus z := by
  obtain ⟨d,P,hP⟩ := generators z
  obtain ⟨A,hA⟩ := relations V h hP
  let f (t : ℝ) (k : Fin d) := aeval (γ t) (P k)
  let M (t : ℝ) (k l : Fin d) := ∑ i, c i * aeval (γ t) (A i k l)
  have hM : ContinuousAt M 0 := by
    refine continuousAt_pi.mpr fun k => continuousAt_pi.mpr fun l => ?_
    exact tendsto_finsetSum univ (fun i _ =>
      ((along hγ.self_of_nhds (A i k l)).continuousAt.tendsto.const_mul (c i)))
  have h0 : f 0 = 0 := funext ((locus_iff hP).mp hx)
  have hf : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (fun k => ∑ l, M t k l * f t l) t := by
    filter_upwards [hγ] with t ht
    refine hasDerivAt_pi.mpr fun k => ?_
    have hv := along ht (P k)
    rw [velocity_sum V c P A hA] at hv
    exact hv
  filter_upwards [linear_zero M f hM h0 hf] with t ht
  exact (locus_iff hP).mpr fun k => congrFun ht k

/-- Local integral curves of every linear combination of the given
fields through any point of the algebraic locus. -/
theorem flow_locus (V : Fin r → ι → MvPolynomial ι Coeff) (c : Fin r → ℂ)
    {z x : ι → ℂ} (h : ∀ i P, P ∈ ideal z → (∑ j, V i j * pderiv j P) ∈ ideal z)
    (hx : x ∈ locus z) :
    ∃ γ : ℝ → ι → ℂ, γ 0 = x ∧
      ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt γ (vel V c (γ t)) t ∧ γ t ∈ locus z := by
  obtain ⟨γ,h0,hγ⟩ := exists_flow V c x
  exact ⟨γ,h0,hγ.and (invariant V c h (h0.symm ▸ hx) hγ)⟩

end A36.Levi
