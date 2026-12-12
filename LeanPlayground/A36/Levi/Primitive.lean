module

public import LeanPlayground.A36.Levi.Torus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Primitive Fourier support for heights and velocities

Taking logarithms of the absolute values turns every coset product into
a zero sum. Differentiating the products gives the same sums for the
relative velocity. Any nonunit frequency is constant on the cosets
of some nontrivial subgroup, so the sums force its Fourier coefficient
to vanish.
-/

@[expose] public noncomputable section

namespace A36.Levi

open Finset MvPolynomial Filter Topology ThreePrime

variable {n : ℕ} [NeZero n]

/-- Even vectors with zero sum on every nontrivial subgroup translate. -/
structure Primitive (v : ZMod n → ℂ) : Prop where
  even : ∀ j, v (-j) = v j
  sum : ∀ (p d : ℕ) [NeZero p], 1 < p → d*p=n → ∀ i : ZMod n,
    ∑ j : ZMod p, v (i + ↑d * ↑j.val) = 0

namespace Primitive

variable {v : ZMod n → ℂ}

theorem zero (h : Primitive v) (hn : 1 < n) : ∑ j, v j = 0 := by
  simpa using h.sum n 1 hn (one_mul n) 0

omit [NeZero n] in
theorem div (h : Primitive v) (c : ℂ) : Primitive (fun j => v j / c) := by
  refine ⟨fun j => by rw [h.even], ?_⟩
  intro p d _ hp hd i
  rw [← sum_div, h.sum p d hp hd i, zero_div]

theorem closed (n : ℕ) [NeZero n] : IsClosed {v : ZMod n → ℂ | Primitive v} := by
  have eq : {v : ZMod n → ℂ | Primitive v} = {v | (∀ j, v (-j) = v j) ∧
      ∀ (p d : ℕ) [NeZero p], 1 < p → d*p=n → ∀ i : ZMod n,
        ∑ j : ZMod p, v (i + ↑d * ↑j.val) = 0} := by
    ext v
    exact ⟨fun h => ⟨h.even,h.sum⟩,fun h => ⟨h.1,h.2⟩⟩
  rw [eq, Set.ofPred_and]
  apply IsClosed.inter
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq (continuous_apply _) (continuous_apply _)
  · simp only [Set.ofPred_forall]
    repeat' apply isClosed_iInter; intro
    exact isClosed_eq (by fun_prop) continuous_const

/-- Coset sums are sufficient to force primitive Fourier support. -/
theorem unit (h : Primitive v) (k : ZMod n) (hk : ¬ IsUnit k) : transform v k = 0 := by
  have hc : ¬ k.val.Coprime n := by
    rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  obtain ⟨p,hp,hk',⟨d,hd⟩⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  let : NeZero p := ⟨hp.ne_zero⟩
  have he : d*p=n := (Nat.mul_comm _ _).trans hd.symm
  have hz : k * (d : ZMod n) = 0 := by
    rw [← ZMod.natCast_zmod_val k, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact (dvd_of_eq hd).trans (Nat.mul_dvd_mul hk' (dvd_refl d))
  have ht (j : ZMod p) : (∑ i, v (i + ↑d * ↑j.val) * character (k*i)) = transform v k := by
    refine Fintype.sum_equiv (Equiv.addRight ((d : ZMod n) * j.val)) _ _ fun i => ?_
    rw [Equiv.coe_addRight, mul_add k, ← mul_assoc k, hz, zero_mul, add_zero]
  have hsum : (∑ _j : ZMod p, transform v k) = 0 := by
    refine Eq.trans (sum_congr rfl fun j _ => (ht j).symm) ?_
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    rw [← sum_mul, h.sum p d hp.one_lt he, zero_mul]
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr hp.ne_zero)

end Primitive

/-- Logarithms of the absolute values have the required coset sums. -/
theorem Torus.log {x : ZMod n → ℂ} (hx : Torus x) :
    Primitive (fun j => (Real.log ‖x j‖ : ℂ)) := by
  refine ⟨fun j => by rw [hx.even], ?_⟩
  intro p d _ hp hd i
  rw [← Complex.ofReal_sum, ← Real.log_prod (fun j _ => norm_ne_zero_iff.mpr (hx.nz _)),
    ← norm_prod, hx.prod p d hp hd i, norm_one, Real.log_one, Complex.ofReal_zero]

/-- Relative velocities of real differentiable curves on the locus. -/
theorem Torus.tangent {γ : ℝ → ZMod n → ℂ} {v : ZMod n → ℂ} (hγ : HasDerivAt γ v 0)
    (ht : ∀ᶠ t in 𝓝 (0:ℝ), Torus (γ t)) : Primitive (fun j => v j / γ 0 j) := by
  have h := ht.self_of_nhds
  have hd := hasDerivAt_pi.mp hγ
  constructor
  · intro j
    have he : (fun t => γ t (-j)) =ᶠ[𝓝 (0:ℝ)] fun t => γ t j :=
      ht.mono fun _ hv => hv.even j
    rw [(hd (-j)).unique ((hd j).congr_of_eventuallyEq he), h.even]
  · intro p d _ hp he i
    let a (j : ZMod p) := i + (d : ZMod n) * j.val
    have hprod : (fun t => ∏ j, γ t (a j)) =ᶠ[𝓝 (0:ℝ)] fun _ => 1 :=
      ht.mono fun _ hv => hv.prod p d hp he i
    have hconst := (hasDerivAt_const (0:ℝ) (1:ℂ)).congr_of_eventuallyEq hprod
    have hd' := HasDerivAt.fun_finsetProd (u := univ)
      (f := fun j t => γ t (a j)) (f' := fun j => v (a j)) (fun j _ => hd _)
    refine Eq.trans (sum_congr rfl fun j _ => ?_) (hd'.unique hconst)
    have hi : (∏ k ∈ univ.erase j, γ 0 (a k)) = (γ 0 (a j))⁻¹ :=
      eq_inv_of_mul_eq_one_left ((prod_erase_mul univ _ (mem_univ j)).trans (h.prod p d hp he i))
    rw [hi, smul_eq_mul, mul_comm _ (v (a j)), div_eq_mul_inv]

/-- Every linear combination of the polynomial tangent fields has
primitive relative velocity at every point on the locus. -/
theorem primitive_vel {r : ℕ} (V : Fin r → ZMod n → MvPolynomial (ZMod n) Coeff)
    (c : Fin r → ℂ) {z x : ZMod n → ℂ}
    (h : ∀ i P, P ∈ ideal z → (∑ j, V i j * pderiv j P) ∈ ideal z)
    (ht : ∀ y ∈ locus z, Torus y) (hx : x ∈ locus z) :
    Primitive (fun j => vel V c x j / x j) := by
  obtain ⟨γ,h0,hγ⟩ := flow_locus V c h hx
  have H := Torus.tangent hγ.self_of_nhds.1 (hγ.mono fun _ ht' => ht _ ht'.2)
  rwa [h0] at H

/-- Primitive support persists in every scaled limit of logarithmic
absolute values. The scale is allowed to vary with the point. -/
theorem real_lim (R : ℕ → ℝ) (z : ℕ → ZMod n → ℂ) (x : ZMod n → ℝ)
    (hz : ∀ k, Torus (z k))
    (hx : ∀ j, Tendsto (fun k => Real.log ‖z k j‖ / R k) atTop (𝓝 (x j))) :
    Primitive (fun j => (x j:ℂ)) := by
  let y (k : ℕ) (j : ZMod n) := ((Real.log ‖z k j‖ / R k : ℝ) : ℂ)
  have hy : Tendsto y atTop (𝓝 (fun j => (x j : ℂ))) :=
    tendsto_pi_nhds.mpr fun j => Complex.continuous_ofReal.continuousAt.tendsto.comp (hx j)
  refine (Primitive.closed n).mem_of_tendsto hy (Eventually.of_forall fun k => ?_)
  change Primitive (y k)
  simpa only [y, Complex.ofReal_div] using (hz k).log.div (R k)

end A36.Levi
