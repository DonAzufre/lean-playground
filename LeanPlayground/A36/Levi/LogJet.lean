module

public import LeanPlayground.A36.Levi.Flow
public import LeanPlayground.A36.Levi.Jet
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring

/-!
# Logarithms along two integral curves

Polynomial evaluation has complex-linear first velocity and quadratic
second velocity in the coefficients of the field. Multiplication of
the coefficients by `I` therefore negates the second velocity. The
same formula holds after taking a local logarithm.
-/

@[expose] public noncomputable section

namespace A36.Levi

open Filter Topology MvPolynomial Finset Complex

private theorem log_norm {f : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (h : HasDerivAt f v t) (hne : f t ≠ 0) :
    HasDerivAt (fun u => Real.log ‖f u‖) (v / f t).re t := by
  have hs : f t / f t ∈ slitPlane := by rw [div_self hne]; exact one_mem_slitPlane
  have hc := reCLM.hasFDerivAt.comp_hasDerivAt t ((h.div_const (f t)).clog_real hs)
  simp only [div_self hne, div_one, reCLM_apply] at hc
  apply (hc.add_const (Real.log ‖f t‖)).congr_of_eventuallyEq
  filter_upwards [h.continuousAt.eventually_ne hne] with u hu
  simp only [Function.comp_apply, reCLM_apply, log_re, norm_div,
    Real.log_div (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hne), sub_add_cancel]

theorem Jet.log_norm_sq {f : ℝ → ℂ} {v w : ℂ} (h : Jet f v w) (hne : f 0 ≠ 0) :
    Jet (fun u => Real.log ‖f u‖) (v / f 0).re ((w*f 0-v*v)/f 0^2).re := by
  obtain ⟨g,hg,rfl,hg'⟩ := h
  have h0 := hg.self_of_nhds
  refine ⟨fun t => (g t / f t).re,?_,rfl,?_⟩
  · filter_upwards [hg,h0.continuousAt.eventually_ne hne] with t ht he
    exact log_norm ht he
  · exact reCLM.hasFDerivAt.comp_hasDerivAt _ (hg'.div h0 hne)

private theorem log_pair {f g : ℝ → ℂ} {v w : ℂ}
    (hf : Jet f v w) (hg : Jet g (I*v) (-w)) (he : g 0 = f 0) (hne : f 0 ≠ 0) :
    HarmonicPair (fun t => Real.log ‖f t‖) (fun t => Real.log ‖g t‖) (v / f 0) := by
  refine ⟨_, hf.log_norm_sq hne, ?_⟩
  have h := hg.log_norm_sq (he ▸ hne)
  rw [he, mul_div_assoc, I_mul_re, mul_mul_mul_comm I v I v, I_mul_I, neg_one_mul,
    neg_mul, neg_sub_neg, ← neg_sub (w * f 0), neg_div, neg_re] at h
  exact h

variable {ι : Type} [Fintype ι] {r : ℕ}

def act (V : Fin r → ι → MvPolynomial ι Coeff) (i : Fin r)
    (P : MvPolynomial ι Coeff) : MvPolynomial ι Coeff :=
  ∑ j, V i j * pderiv j P

def speed (V : Fin r → ι → MvPolynomial ι Coeff) (c : Fin r → ℂ)
    (P : MvPolynomial ι Coeff) (x : ι → ℂ) : ℂ := ∑ i, c i * aeval x (act V i P)

variable {V : Fin r → ι → MvPolynomial ι Coeff} {c : Fin r → ℂ}

theorem along_speed {γ : ℝ → ι → ℂ} {t : ℝ} (h : HasDerivAt γ (vel V c (γ t)) t)
    (P : MvPolynomial ι Coeff) : HasDerivAt (fun u => aeval (γ u) P) (speed V c P (γ t)) t := by
  have hd := along h P
  simp only [vel,sum_mul,mul_assoc] at hd
  rw [sum_comm] at hd
  simp only [speed,act,map_sum,map_mul,mul_sum]
  exact hd

private theorem along_jet {γ : ℝ → ι → ℂ}
    (h : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt γ (vel V c (γ t)) t)
    (P : MvPolynomial ι Coeff) :
    Jet (fun t => aeval (γ t) P) (speed V c P (γ 0))
      (∑ i, c i * speed V c (act V i P) (γ 0)) := by
  refine ⟨fun t => speed V c P (γ t), h.mono fun _ ht => along_speed ht P, rfl, ?_⟩
  exact HasDerivAt.fun_sum fun i _ => (along_speed h.self_of_nhds (act V i P)).const_mul (c i)

theorem log_harmonic {γ η : ℝ → ι → ℂ}
    (hγ : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt γ (vel V c (γ t)) t)
    (hη : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt η (vel V (fun i => I*c i) (η t)) t)
    {x : ι → ℂ} (h0 : γ 0 = x) (h1 : η 0 = x)
    (P : MvPolynomial ι Coeff) (hP : aeval x P ≠ 0) :
    HarmonicPair (fun t => Real.log ‖aeval (γ t) P‖) (fun t => Real.log ‖aeval (η t) P‖)
      (speed V c P x / aeval x P) := by
  have h := along_jet hη P
  have hs (Q : MvPolynomial ι Coeff) :
      speed V (fun i => I*c i) Q (η 0) = I * speed V c Q (γ 0) := by
    simp only [speed,h0,h1,mul_sum,mul_assoc]
  simp only [hs, mul_mul_mul_comm I _ I, I_mul_I, neg_one_mul, sum_neg_distrib] at h
  have he : aeval (η 0) P = aeval (γ 0) P := by rw [h0,h1]
  have H := log_pair (along_jet hγ P) h he (by simpa only [h0] using hP)
  simpa only [h0] using H

theorem log_coord {γ η : ℝ → ι → ℂ}
    (hγ : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt γ (vel V c (γ t)) t)
    (hη : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt η (vel V (fun i => I*c i) (η t)) t)
    {x : ι → ℂ} (h0 : γ 0 = x) (h1 : η 0 = x) (j : ι) (hj : x j ≠ 0) :
    HarmonicPair (fun t => Real.log ‖γ t j‖) (fun t => Real.log ‖η t j‖)
      (vel V c x j / x j) := by
  classical
  have ha (i : Fin r) : act V i (X j) = V i j := by
    unfold act
    rw [sum_eq_single j]
    · rw [pderiv_X_self,mul_one]
    · intro k _ hk
      rw [pderiv_X_of_ne hk.symm, mul_zero]
    · exact fun h => (h (mem_univ j)).elim
  simpa only [aeval_X, speed, ha, vel] using
    log_harmonic hγ hη h0 h1 (X j) (by rwa [aeval_X])

end A36.Levi
