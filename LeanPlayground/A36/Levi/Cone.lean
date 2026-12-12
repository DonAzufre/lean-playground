module

public import LeanPlayground.A36.Levi.Quadratic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Limits of rescaled logarithmic heights

The closed cone is defined by closures of tails, so no assertion
about algebraic tropicalization is needed. A strict local minimum
on the cone yields a separating sphere for large finite scales.
-/

@[expose] public noncomputable section

namespace A36.Levi

open Filter Topology Metric

variable {ι : Type} [Fintype ι]

def cone (S : Set (ι → ℂ)) : Set (ι → ℝ) :=
  ⋂ k : ℕ, closure {u | ∃ (R : ℝ) (x : ι → ℂ), (k:ℝ) < R ∧ x ∈ S ∧ height R x = u}

omit [Fintype ι] in
theorem cone_closed (S : Set (ι → ℂ)) : IsClosed (cone S) :=
  isClosed_iInter fun _ => isClosed_closure

variable {S : Set (ι → ℂ)} {w : ι → ℝ}

omit [Fintype ι] in
theorem in_cone {R : ℕ → ℝ} {x : ℕ → ι → ℂ} (hR : Tendsto R atTop atTop)
    (hx : ∀ k, x k ∈ S) (hw : Tendsto (fun k => height (R k) (x k)) atTop (𝓝 w)) :
    w ∈ cone S := by
  refine Set.mem_iInter.mpr fun k => mem_closure_of_tendsto hw ?_
  filter_upwards [hR.eventually (eventually_gt_atTop (k:ℝ))] with l hl
  exact ⟨R l,x l,hl,hx l,rfl⟩

theorem cone_seq (h : w ∈ cone S) :
    ∃ (R : ℕ → ℝ) (x : ℕ → ι → ℂ), Tendsto R atTop atTop ∧ (∀ k, x k ∈ S) ∧
      Tendsto (fun k => height (R k) (x k)) atTop (𝓝 w) := by
  have H (k : ℕ) : ∃ (R : ℝ) (x : ι → ℂ), (k:ℝ) < R ∧ x ∈ S ∧
      dist (height R x) w < 1 / ((k:ℝ)+1) := by
    obtain ⟨u,⟨R,x,hR,hx,rfl⟩,hd⟩ :=
      Metric.mem_closure_iff.mp (Set.mem_iInter.mp h k) (1/((k:ℝ)+1)) (by positivity)
    exact ⟨R,x,hR,hx,by rwa [dist_comm]⟩
  choose R x hR hx hw using H
  refine ⟨R,x,tendsto_atTop_mono (fun k => (hR k).le) tendsto_natCast_atTop_atTop,hx,
    tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => dist_nonneg) (fun k => (hw k).le)

theorem cone_scale (hw : w ∈ cone S) {c : ℝ} (hc : 0 < c) :
    (fun i => c * w i) ∈ cone S := by
  obtain ⟨R,x,hR,hx,he⟩ := cone_seq hw
  refine in_cone (hR.atTop_div_const hc) hx (tendsto_pi_nhds.mpr fun i => ?_)
  simpa only [height,div_div_eq_mul_div,mul_comm _ c,mul_div_assoc] using
    (tendsto_pi_nhds.mp he i).const_mul c

theorem cone_nonzero (i : ι) (hu : ∀ B : ℝ, ∃ x ∈ S, B < ‖x i‖) :
    ∃ w ∈ cone S, w ≠ 0 := by
  choose x hx hb using fun k : ℕ => hu (Real.exp k)
  let R (k : ℕ) := ‖height 1 (x k)‖
  have h (k : ℕ) : (k:ℝ) < R k := by
    have hi : (k:ℝ) < Real.log ‖x k i‖ := by
      rw [← Real.exp_lt_exp,Real.exp_log ((Real.exp_pos _).trans (hb k))]
      exact hb k
    refine lt_of_lt_of_le ?_ (norm_le_pi_norm (height 1 (x k)) i)
    simpa only [height,div_one,Real.norm_eq_abs] using hi.trans_le (le_abs_self _)
  have hR := tendsto_atTop_mono (fun k => (h k).le) tendsto_natCast_atTop_atTop
  have hs (k : ℕ) : height (R k) (x k) ∈ sphere (0 : ι → ℝ) 1 := by
    have hr : 0 < R k := (Nat.cast_nonneg k).trans_lt (h k)
    have he : height (R k) (x k) = (R k)⁻¹ • height 1 (x k) := by
      ext j
      simp only [height, Pi.smul_apply, smul_eq_mul, inv_one, one_mul, div_eq_inv_mul]
    rw [mem_sphere, dist_zero_right,he,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr]
    exact inv_mul_cancel₀ hr.ne'
  obtain ⟨w,hw,φ,hφ,he⟩ := (isCompact_sphere (0 : ι → ℝ) 1).tendsto_subseq hs
  refine ⟨w,in_cone (hR.comp hφ.tendsto_atTop) (fun k => hx (φ k)) he,?_⟩
  intro e
  simp [e] at hw

/-- Inside a small closed ball the center is the only minimizing height.
The comparison holds on the boundary at all sufficiently large scales. -/
theorem separating_sphere (hw : w ∈ cone S) {Q : (ι → ℝ) → ℝ} (hc : Continuous Q)
    (hm : ∀ᶠ u in 𝓝 w, u ∈ cone S → u ≠ w → Q w < Q u) :
    ∃ (ρ R δ : ℝ) (x : ι → ℂ), 0 < δ ∧ 0 < ρ ∧ 0 < R ∧ x ∈ S ∧ dist (height R x) w < ρ ∧
      ∀ y ∈ S, dist (height R y) w = ρ → Q (height R x) + δ < Q (height R y) := by
  obtain ⟨ρ,hρ,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hm
  obtain ⟨R,x,hR,hx,hw'⟩ := cone_seq hw
  by_contra! hn
  have H (k : ℕ) : ∃ l : ℕ, k ≤ l ∧ 0 < R l ∧ dist (height (R l) (x l)) w < ρ :=
    ((eventually_ge_atTop k).and ((hR.eventually (eventually_gt_atTop 0)).and
      (hw'.eventually (Metric.ball_mem_nhds w hρ)))).exists
  choose l hl hl' hd using H
  choose y hy hy' hle using fun k => hn ρ (R (l k)) (1/((k:ℝ)+1)) (x (l k)) (by positivity) hρ (hl' k) (hx _) (hd k)
  let u (k : ℕ) := height (R (l k)) (y k)
  have hu (k : ℕ) : u k ∈ sphere w ρ := hy' k
  obtain ⟨b,hb,φ,hφ,hlim⟩ := (isCompact_sphere w ρ).tendsto_subseq hu
  have hlm := (tendsto_atTop_mono hl tendsto_id).comp hφ.tendsto_atTop
  have hb' : b ∈ cone S := in_cone (hR.comp hlm) (fun k => hy (φ k)) hlim
  have hne : b ≠ w := by
    intro e
    rw [mem_sphere,e,dist_self] at hb
    exact hρ.ne hb
  have hlt := he (sphere_subset_closedBall hb) hb' hne
  have hδ : Tendsto (fun k => 1/((φ k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hQ := (hc.continuousAt.tendsto.comp (hw'.comp hlm)).add hδ
  rw [add_zero] at hQ
  exact hlt.not_ge (le_of_tendsto_of_tendsto (hc.continuousAt.tendsto.comp hlim)
    hQ (Eventually.of_forall fun k => hle (φ k)))

end A36.Levi
