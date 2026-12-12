module

public import LeanPlayground.A36.Levi.Homogeneous
public import LeanPlayground.A36.Levi.Coeff
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict quadratic upper supports

For a nonzero gap we use its second-order Taylor polynomial plus
arbitrarily small positive curvature. At zero the negative absolute
value allows arbitrarily large negative curvature. A finite intersection
of neighborhoods suffices for all ordered pairs.
-/

@[expose] public noncomputable section

namespace A36.Levi

open Finset Filter Topology

private def residual (d a b t : ℝ) := a*t^2 + b*t - (|t|^3 - d*|t|)

private theorem positive_support (d : ℝ) {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    ∃ b : ℝ, ∀ᶠ y in 𝓝 x, y ≠ x →
      residual d (3*|x|+δ) b x < residual d (3*|x|+δ) b y := by
  refine ⟨-3*x^2-2*δ*x-d,?_⟩
  filter_upwards [eventually_gt_nhds hx,eventually_lt_nhds (lt_add_of_pos_right x hδ)] with y hy hd hn
  unfold residual
  rw [abs_of_pos hx,abs_of_pos hy]
  linarith only [mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)) (sub_pos.mpr hd)]

private theorem support (d δ L x : ℝ) (hd : 0 < d) (hδ : 0 < δ) :
    ∃ b : ℝ, ∀ᶠ y in 𝓝 x, y ≠ x →
      residual d (3*|x|+δ-(if x = 0 then L else 0)) b x <
      residual d (3*|x|+δ-(if x = 0 then L else 0)) b y := by
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · obtain ⟨b,hb⟩ := positive_support d hδ (neg_pos.mpr hx)
    refine ⟨-b,?_⟩
    filter_upwards [continuous_neg.continuousAt.tendsto.eventually hb] with y hy hn
    have h := hy (fun e => hn (neg_injective e))
    simp only [residual,abs_neg,neg_sq, mul_neg,ite_eq_right hx.ne,sub_zero,neg_mul] at h ⊢
    exact h
  · refine ⟨0,?_⟩
    have hc : Continuous (fun y : ℝ => |y|^2 + L*|y|) := by fun_prop
    have he : |(0:ℝ)|^2 + L*|(0:ℝ)| < d := by simpa using hd
    filter_upwards [hc.continuousAt.tendsto.eventually (eventually_lt_nhds he)] with y hy hn
    have hp := mul_lt_mul_of_pos_right hy (abs_pos.mpr hn)
    simp only [residual,ite_true,abs_zero,mul_zero,zero_add,zero_mul,sub_zero]
    rw [← sq_abs y]
    linarith only [hp,mul_pos hδ (sq_pos_of_ne_zero (abs_ne_zero.mpr hn))]
  · rw [ite_eq_right hx.ne',sub_zero]
    exact positive_support d hδ hx

variable {ι : Type} [Fintype ι] {S : Set (ι → ℂ)}

private theorem diff_residual (w : ι → ℝ) (lam δ L d : ℝ) (B : ι → ι → ℝ) (u : ι → ℝ) :
    quad (coeff w lam δ L) B u - potential lam d u =
      ∑ i, ∑ j, residual d (3*|w i - w j|+δ-(if w i-w j = 0 then L else 0))
        (B i j) (u i-u j) := by
  unfold quad potential moment
  simp only [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [residual, coeff, sq_abs, pow_one,sub_eq_zero]
  ring

private theorem unequal_gap {u w : ι → ℝ} (hu : ∑ i, u i = 0) (hw : ∑ i, w i = 0)
    (hne : u ≠ w) : ∃ i j, u i-u j ≠ w i-w j := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  refine ⟨i,?_⟩
  by_contra! h
  have e := sum_congr (s₁ := univ) rfl (fun j _ => h j)
  rw [sum_sub_distrib,sum_sub_distrib,hu,hw,sub_zero,sub_zero,
    sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at e
  let : Nonempty ι := ⟨i⟩
  exact hi (mul_left_cancel₀ (by positivity : (Fintype.card ι:ℝ) ≠ 0) e)

theorem strict_support (hzero : ∀ u ∈ cone S, ∑ i, u i = 0)
    {w : ι → ℝ} (hw : w ∈ cone S) {lam d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ)
    (hm : ∀ u ∈ cone S, potential lam d w ≤ potential lam d u) (L : ℝ) :
    ∃ B : ι → ι → ℝ, ∀ᶠ u in 𝓝 w, u ∈ cone S → u ≠ w →
      quad (coeff w lam δ L) B w < quad (coeff w lam δ L) B u := by
  choose B hB using fun i j => support d δ L (w i-w j) hd hδ
  let F (v : ι → ℝ) (i j : ι) :=
    residual d (3*|w i-w j|+δ-(if w i-w j = 0 then L else 0)) (B i j) (v i-v j)
  have he : ∀ᶠ u in 𝓝 w, ∀ i j, u i-u j ≠ w i-w j → F w i j < F u i j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have ht : Tendsto (fun u : ι → ℝ => u i - u j) (𝓝 w) (𝓝 (w i - w j)) :=
      ((continuous_apply i).sub (continuous_apply j)).continuousAt.tendsto
    exact ht.eventually (hB i j)
  refine ⟨B,?_⟩
  filter_upwards [he] with u h hu hne
  have hle (i j : ι) : F w i j ≤ F u i j := by
    by_cases e : u i-u j = w i-w j
    · exact le_of_eq (by unfold F; rw [e])
    exact (h i j e).le
  obtain ⟨i,j,hij⟩ := unequal_gap (hzero _ hu) (hzero _ hw) hne
  have hlt : quad (coeff w lam δ L) B w - potential lam d w <
      quad (coeff w lam δ L) B u - potential lam d u := by
    rw [diff_residual,diff_residual]
    exact sum_lt_sum (fun i _ => sum_le_sum fun j _ => hle i j)
      ⟨i,mem_univ _,sum_lt_sum (fun j _ => hle i j) ⟨j,mem_univ _,h i j hij⟩⟩
  linarith only [hlt,hm u hu]

end A36.Levi
