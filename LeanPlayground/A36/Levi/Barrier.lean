module

public import LeanPlayground.A36.Levi.Cone
public import LeanPlayground.A36.Levi.Torus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Transferring a strict minimum from the cone to the algebraic locus

On a compact logarithmic shell, maximize the modulus of the denominator
times an exponential weight. It vanishes on the exceptional set. The
separating sphere ensures that a maximizer is an interior point relative
to the locus, so the ordinary quadratic test applies.
-/

@[expose] public noncomputable section

namespace A36.Levi

open Filter Topology Metric MvPolynomial

variable {ι : Type} [Fintype ι] {z : ι → ℂ}

omit [Fintype ι] in
theorem height_continuousAt (R : ℝ) {x : ι → ℂ} (hx : ∀ j, x j ≠ 0) :
    ContinuousAt (height R) x := by
  apply continuousAt_pi.mpr
  intro j
  unfold height
  exact
    (((continuous_apply j : Continuous (fun p : ι → ℂ => p j)).continuousAt.norm).log (norm_ne_zero_iff.mpr (hx j))).div_const R

private theorem shell_compact (hn : ∀ x ∈ locus z, ∀ j, x j ≠ 0)
    (w : ι → ℝ) (ρ R : ℝ) (hR : 0 < R) :
    IsCompact (locus z ∩ height R ⁻¹' closedBall w ρ) := by
  have hc : ContinuousOn (height R) (locus z) := fun x hx =>
    (height_continuousAt R (hn x hx)).continuousWithinAt
  refine isCompact_of_isClosed_isBounded
    (hc.preimage_isClosed_of_isClosed (locus_closed z) isClosed_closedBall)
    ((isBounded_iff_subset_closedBall 0).mpr ⟨Real.exp ((ρ+‖w‖)*R),?_⟩)
  intro x hx
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (Real.exp_pos _).le]
  have h₀ : dist (height R x) w ≤ ρ := hx.2
  have h₁ : ‖height R x‖ ≤ ρ + ‖w‖ :=
    (norm_le_norm_sub_add _ _).trans (add_le_add_left (by rwa [← dist_eq_norm]) _)
  intro i
  apply (Real.le_exp_log _).trans
  rw [Real.exp_le_exp, ← div_le_iff₀ hR]
  exact (le_abs_self _).trans ((norm_le_pi_norm (height R x) i).trans h₁)

def regular (z : ι → ℂ) (D : MvPolynomial ι Coeff) : Set (ι → ℂ) :=
  {x | x ∈ locus z ∧ aeval x D ≠ 0}

theorem finite_minimum (hn : ∀ x ∈ locus z, ∀ j, x j ≠ 0)
    (D : MvPolynomial ι Coeff) (A B : ι → ι → ℝ)
    {w : ι → ℝ} (hw : w ∈ cone (regular z D))
    (hm : ∀ᶠ u in 𝓝 w, u ∈ cone (regular z D) → u ≠ w → quad A B w < quad A B u) :
    ∃ (x : ι → ℂ) (R T : ℝ), x ∈ regular z D ∧ 0 < R ∧ 0 < T ∧
      ∀ᶠ y in 𝓝 x, y ∈ locus z → cost A B D R T x ≤ cost A B D R T y := by
  obtain ⟨ρ,R,δ,p,hδ,_,hR,⟨hp,hp'⟩,hρ,hsep⟩ :=
    separating_sphere hw (quad_continuous A B) hm
  let K := locus z ∩ height R ⁻¹' closedBall w ρ
  have hc : IsCompact K := shell_compact hn w ρ R hR
  have hpk : p ∈ K := ⟨hp,hρ.le⟩
  have hD : Continuous (fun y : ι → ℂ => aeval y D) := (smooth_eval D).continuous
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hD.continuousOn
  have hp0 := norm_pos_iff.mpr hp'
  obtain ⟨T,hT⟩ := exists_gt (max 0 ((M - Real.log ‖aeval p D‖)/δ))
  have hT0 : 0 < T := (le_max_left _ _).trans_lt hT
  let Q (y : ι → ℂ) := quad A B (height R y)
  let F (y : ι → ℂ) := ‖aeval y D‖ * Real.exp (-(T*Q y))
  have hQ : ContinuousOn Q K := fun y hy =>
    ((quad_continuous A B).continuousAt.comp (height_continuousAt R (hn y hy.1))).continuousWithinAt
  have hF : ContinuousOn F K :=
    hD.norm.continuousOn.mul ((continuousOn_const.mul hQ).neg.rexp)
  obtain ⟨x,hx,hmax⟩ := hc.exists_isMaxOn ⟨p,hpk⟩ hF
  have hx0 : 0 < ‖aeval x D‖ := pos_of_mul_pos_left
    ((mul_pos hp0 (Real.exp_pos _)).trans_le (show F p ≤ F x from hmax hpk)) (Real.exp_pos _).le
  have hx' := norm_pos_iff.mp hx0
  have hcost (y : ι → ℂ) (hy : y ∈ K) (hy' : aeval y D ≠ 0) :
      cost A B D R T x ≤ cost A B D R T y := by
    have he := Real.log_le_log (mul_pos (norm_pos_iff.mpr hy') (Real.exp_pos _))
      (show F y ≤ F x from hmax hy)
    unfold F at he
    rw [Real.log_mul (norm_ne_zero_iff.mpr hy') (Real.exp_pos _).ne',
      Real.log_mul hx0.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp] at he
    unfold cost
    unfold Q at he
    linarith
  have hi : dist (height R x) w < ρ := by
    apply lt_of_le_of_ne (show dist (height R x) w ≤ ρ from hx.2)
    intro h
    have hs := mul_lt_mul_of_pos_left (hsep x ⟨hx.1,hx'⟩ h) hT0
    have hl := (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hT)
    have hcp := hcost p hpk hp'
    unfold cost at hcp
    linarith only [hs,hl,hcp,Real.log_le_sub_one_of_pos hx0,hM x hx]
  refine ⟨x,R,T,⟨hx.1,hx'⟩,hR,hT0,?_⟩
  have he := (height_continuousAt R (hn x hx.1)).tendsto.eventually
    (isOpen_ball.eventually_mem (show height R x ∈ ball w ρ from hi))
  filter_upwards [he,hD.continuousAt.eventually_ne hx'] with y hy hy' hl
  exact hcost y ⟨hl,ball_subset_closedBall hy⟩ hy'

theorem cone_test {r : ℕ} (hn : ∀ x ∈ locus z, ∀ j, x j ≠ 0)
    (V : Fin r → ι → MvPolynomial ι Coeff)
    (hV : ∀ i P, P ∈ ideal z → (∑ j, V i j * pderiv j P) ∈ ideal z)
    (D : MvPolynomial ι Coeff) (A B : ι → ι → ℝ)
    {w : ι → ℝ} (hw : w ∈ cone (regular z D))
    (hm : ∀ᶠ u in 𝓝 w, u ∈ cone (regular z D) → u ≠ w → quad A B w < quad A B u) :
    ∃ x ∈ regular z D, ∀ c, 0 ≤ form A (fun i => vel V c x i / x i) := by
  obtain ⟨x,R,T,hx,hR,hT,he⟩ := finite_minimum hn D A B hw hm
  exact ⟨x,hx,quadratic_test hx.1 (hn x hx.1) V hV D hx.2 A B hR hT he⟩

end A36.Levi
