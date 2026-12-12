module

public import LeanPlayground.A36.Levi.Cone
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A homogeneous variational problem on the cone

Minimize the sum of cubed pairwise distances minus a small multiple
of the cube of the sum of distances. Both parts scale in the same way.
The tangent-line inequality for a cube then gives a global minimum
of a sum of scalar potentials with a positive absolute-value penalty.
-/

@[expose] public noncomputable section

namespace A36.Levi

open Finset Filter Topology

variable {ι : Type} [Fintype ι] {S : Set (ι → ℂ)} {n : ℝ}

def moment (d : ℕ) (u : ι → ℝ) : ℝ := ∑ i, ∑ j, |u i - u j|^d

private def objective (ε : ℝ) (u : ι → ℝ) : ℝ :=
  moment 3 u - ε * (moment 1 u)^3

def potential (lam d : ℝ) (u : ι → ℝ) : ℝ :=
  moment 3 u - d * moment 1 u - 3/4 * lam * moment 2 u

private theorem moment_scale (d : ℕ) (u : ι → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    moment d (fun i => s * u i) = s^d * moment d u := by
  simp only [moment, ← mul_sub, abs_mul, abs_of_nonneg hs,mul_pow,← mul_sum]

private theorem moment_two (hn : (Fintype.card ι : ℝ) = n) (u : ι → ℝ)
    (hu : ∑ i, u i = 0) : moment 2 u = 2*n*∑ i, u i ^ 2 := by
  simp only [moment, sq_abs, sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    hu, mul_zero, sub_zero, sum_const, card_univ, hn, nsmul_eq_mul]
  ring

private theorem normalize (hn : 0 < n) {u : ι → ℝ} (hu : u ∈ cone S) (hu' : u ≠ 0) :
    ∃ (v : ι → ℝ) (s : ℝ), v ∈ cone S ∧ (∑ i, v i^2) = n ∧ 0 < s ∧
      u = fun i => s * v i := by
  have hp : 0 < ∑ i, u i ^ 2 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hu'
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
  let s := Real.sqrt ((∑ i, u i^2)/n)
  have hs : 0 < s := by unfold s; positivity
  have he : s^2 = (∑ i, u i^2)/n := Real.sq_sqrt (by positivity)
  refine ⟨fun i => s⁻¹ * u i,s,cone_scale hu (inv_pos.mpr hs),?_,hs,?_⟩
  · simp only [mul_pow, ← mul_sum, inv_pow,he]
    field_simp
  · exact funext fun i => (mul_inv_cancel_left₀ hs.ne' _).symm

private theorem sphere_compact (S : Set (ι → ℂ)) (n : ℝ) :
    IsCompact (cone S ∩ {v : ι → ℝ | (∑ i, v i^2) = n}) := by
  refine (isCompact_closedBall (0 : ι → ℝ) (Real.sqrt n)).of_isClosed_subset
    ((cone_closed S).inter (isClosed_eq (by fun_prop) continuous_const)) ?_
  intro v hv
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((single_le_sum (f := fun i => v i ^ 2)
    (fun i _ => sq_nonneg _) (mem_univ i)).trans_eq hv.2)

private theorem bounds (hn : (Fintype.card ι : ℝ) = n) (hn₀ : 0 < n) (w : ι → ℝ)
    (h₁ : ∑ i, w i = 0) (h₂ : ∑ i, w i^2 = n) :
    0 < moment 1 w ∧ moment 1 w ≤ 3*n^2 ∧ n^2 ≤ moment 3 w := by
  have he : moment 2 w = 2*n^2 := by rw [moment_two hn w h₁,h₂]; ring
  have hp : 0 < moment 1 w := by
    have h : 0 ≤ moment 1 w := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
    by_contra! hle
    have hzero := (sum_eq_zero_iff_of_nonneg (fun i _ =>
      sum_nonneg fun j _ => pow_nonneg (abs_nonneg (w i - w j)) 1)).mp (hle.antisymm h)
    have heq (i j : ι) : |w i - w j| = 0 := by
      simpa only [pow_one] using (sum_eq_zero_iff_of_nonneg
        (fun j _ => pow_nonneg (abs_nonneg (w i - w j)) 1)).mp (hzero i (mem_univ i)) j (mem_univ j)
    simp [moment,heq] at he
    nlinarith
  have hlow : moment 2 w ≤ moment 3 w + n^2 := by
    have h : ∀ t : ℝ, 0 ≤ t → t^2 ≤ t^3+1 := by
      intro t ht
      rcases le_total t 1 with ha|ha
      · nlinarith [pow_nonneg ht 3]
      · nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ha)]
    have ha := sum_le_sum (s := univ) fun i _ =>
      sum_le_sum (s := univ) fun j _ => h _ (abs_nonneg (w i-w j))
    simpa only [moment, sum_add_distrib,sum_const,card_univ,hn,nsmul_eq_mul,mul_one,sq] using ha
  refine ⟨hp,?_,by linarith⟩
  have h : moment 1 w ≤ moment 2 w + n^2 := by
    have ha := sum_le_sum (s := univ) fun i _ =>
      sum_le_sum (s := univ) fun j _ => show |w i - w j| ≤ |w i - w j| ^ 2 + 1 by
        nlinarith [sq_nonneg (|w i-w j| - 1/2)]
    simpa only [moment,pow_one,sum_add_distrib,sum_const,card_univ,hn,nsmul_eq_mul,mul_one,sq] using ha
  linarith

private theorem cube_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    3*x^2*(y-x) ≤ y^3-x^3 := by
  linarith only [mul_nonneg (sq_nonneg (y-x)) (show 0 ≤ y+2*x by positivity)]

private theorem radial (hn : (Fintype.card ι : ℝ) = n) (hn₀ : 0 < n)
    (hzero : ∀ u ∈ cone S, ∑ i, u i = 0) {ε lam : ℝ} (hl : 0 ≤ lam)
    (hm : ∀ v ∈ cone S, (∑ i, v i^2) = n → lam*n^2 ≤ objective ε v)
    (u : ι → ℝ) (hu : u ∈ cone S) :
    3/4 * lam * moment 2 u - lam*n^2/2 ≤ objective ε u := by
  by_cases h : u = 0
  · simp [h,objective,moment]
    positivity
  obtain ⟨v,s,hv,hv₂,hs,rfl⟩ := normalize hn₀ hu h
  have h₂ : moment 2 v = 2*n^2 := by rw [moment_two hn v (hzero v hv),hv₂]; ring
  have hr : 3/2 * s^2 - 1/2 ≤ s^3 := by
    linarith only [mul_nonneg (sq_nonneg (s-1)) (show 0 ≤ 2*s+1 by positivity)]
  have he := mul_le_mul_of_nonneg_left (hm v hv hv₂) (pow_nonneg hs.le 3)
  unfold objective at *
  rw [moment_scale _ _ hs.le,moment_scale _ _ hs.le,moment_scale _ _ hs.le,h₂,pow_one]
  linarith only [he,mul_le_mul_of_nonneg_left hr (show 0 ≤ lam*n^2 by positivity)]

theorem choose_minimum (hn : (Fintype.card ι : ℝ) = n) (hn₀ : 0 < n)
    (hzero : ∀ u ∈ cone S, ∑ i, u i = 0) (hne : ∃ u ∈ cone S, u ≠ 0)
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1) :
    ∃ (w : ι → ℝ) (lam d : ℝ), w ∈ cone S ∧ (∑ i, w i^2) = n ∧ 0 < d ∧
      moment 3 w / n^2 ≤ lam + τ ∧ ∀ u ∈ cone S, potential lam d w ≤ potential lam d u := by
  obtain ⟨u,hu,hu'⟩ := hne
  obtain ⟨v,_,hv,hv₂,_⟩ := normalize hn₀ hu hu'
  let ε := τ*n^2 / (3*n^2)^3
  have he : 0 < ε := by unfold ε; positivity
  have hc : Continuous (objective (ι := ι) ε) := by unfold objective moment; fun_prop
  obtain ⟨w,⟨hw,h₂⟩,hm⟩ := (sphere_compact S n).exists_isMinOn ⟨v,hv,hv₂⟩ hc.continuousOn
  change ∑ i, w i ^ 2 = n at h₂
  obtain ⟨hp,ha,hb⟩ := bounds hn hn₀ w (hzero w hw) h₂
  have he' : ε*(moment 1 w)^3 ≤ τ*n^2 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le ha 3) he.le).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity)
  let lam := objective ε w / n^2
  have heq : lam*n^2 = moment 3 w - ε*(moment 1 w)^3 := div_mul_cancel₀ _ (by positivity)
  have hl : 0 ≤ lam := by
    apply nonneg_of_mul_nonneg_left _ (show 0 < n^2 by positivity)
    linarith only [heq,he',hb,mul_le_mul_of_nonneg_right hτ' (sq_nonneg n)]
  refine ⟨w,lam,3*ε*(moment 1 w)^2,hw,h₂,by positivity,?_,?_⟩
  · rw [div_le_iff₀ (by positivity : 0 < n^2)]
    linarith only [heq,he']
  intro y hy
  have hrad := radial hn hn₀ hzero hl (ε := ε)
    (fun a ha h₂ => heq.le.trans (hm ⟨ha,h₂⟩)) y hy
  have hw₂ := moment_two hn w (hzero w hw)
  rw [h₂] at hw₂
  have hy₁ : 0 ≤ moment 1 y := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  unfold objective at hrad
  unfold potential
  rw [hw₂]
  linarith only [hrad,heq,mul_le_mul_of_nonneg_left (cube_tangent hp.le hy₁) he.le]

end A36.Levi
