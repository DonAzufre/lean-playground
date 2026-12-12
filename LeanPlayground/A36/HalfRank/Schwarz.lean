module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extrapolating small values of an entire function

At a node `a`, replace `f` by its divided difference
`(f(z) - f(a)) / (z - a)`, extended analytically across `a`.
One node disappears, and the bounds at the other nodes and on the
outer circle change by explicit factors. Iterating gives a Schwarz
estimate with an error term for approximate zeros.
-/

@[expose] public section

namespace A36.HalfRank

open Metric

private theorem step_bound {r R δ ε B : ℝ} (hr : 0 < r) (hR : 4 * r ≤ R)
    (hδ : 0 < δ) (hδr : δ ≤ 2 * r) (hε : 0 ≤ ε) (k : ℕ) :
    2 * r * (2 * (B + ε) / R * (4 * r / R) ^ k + 2 * ε / δ * (2 * R / δ) ^ k) + ε ≤
      B * (4 * r / R) ^ (k + 1) + ε * (2 * R / δ) ^ (k + 1) := by
  have hR' : 0 < R := by linarith
  have ha : (4 * r / R) ^ (k + 1) ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one hR').2 hR)
  have hb : 1 ≤ (2 * R / δ) ^ k := one_le_pow₀ ((one_le_div hδ).2 (by linarith))
  have hc : 2 + 4 * r / δ ≤ 2 * R / δ := by
    rw [← le_sub_iff_add_le, ← sub_div, le_div_iff₀ hδ]
    linarith
  calc
    _ = B * (4 * r / R) ^ (k + 1) +
        ε * ((4 * r / R) ^ (k + 1) + 4 * r / δ * (2 * R / δ) ^ k + 1) := by
      rw [pow_succ]
      ring
    _ ≤ _ := by
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hε)
      rw [pow_succ' (2 * R / δ)]
      linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ (2 * R / δ) ^ k by positivity)]

private theorem dslope_bound (f : ℂ → ℂ) (a z : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hz : δ ≤ ‖z - a‖) : ‖dslope f a z‖ ≤ (‖f z‖ + ‖f a‖) / δ := by
  rw [le_div_iff₀ hδ, mul_comm]
  exact (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans
    (by rw [← norm_smul, sub_smul_dslope]; exact norm_sub_le _ _)

/-- If the values of an entire function at separated nodes in a small disk
are bounded by `ε`, its bound `B` on the outer circle contracts geometrically
on the small disk, up to an explicit error depending on `ε`. -/
theorem schwarz {ι : Type*} (s : Finset ι) (u : ι → ℂ) (f : ℂ → ℂ)
    (hf : Differentiable ℂ f) (r R δ ε B : ℝ) (hr : 0 < r) (hR : 4 * r ≤ R)
    (hδ : 0 < δ) (hδr : δ ≤ 2 * r) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hu : ∀ i ∈ s, ‖u i‖ ≤ r) (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ ‖u i - u j‖)
    (hsmall : ∀ i ∈ s, ‖f (u i)‖ ≤ ε)
    (hbig : ∀ w : ℂ, ‖w‖ = R → ‖f w‖ ≤ B)
    (z : ℂ) (hz : ‖z‖ ≤ r) :
    ‖f z‖ ≤ B * (4 * r / R) ^ s.card + ε * (2 * R / δ) ^ s.card := by
  classical
  have hR' : 0 < R := by linarith
  induction s using Finset.induction_on generalizing f B ε with
  | empty =>
    simp only [Finset.card_empty, pow_zero, mul_one]
    refine le_trans ?_ (le_add_of_nonneg_right hε)
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_ball (x := (0 : ℂ)) (r := R)) hf.diffContOnCl ?_ ?_
    · intro w hw
      exact hbig w (by simpa [mem_sphere_iff_norm] using frontier_ball_subset_sphere hw)
    · exact subset_closure (by simpa [mem_ball] using (show ‖z‖ < R by linarith))
  | @insert i s hi ih =>
    have hui := hu i (Finset.mem_insert_self i s)
    have hfi := hsmall i (Finset.mem_insert_self i s)
    have hg : Differentiable ℂ (dslope f (u i)) :=
      fun w => ((hf.analyticAt w).dslope (u i)).differentiableAt
    have hgs (j : ι) (hj : j ∈ s) : ‖dslope f (u i) (u j)‖ ≤ 2 * ε / δ := by
      have hj' : j ∈ insert i s := Finset.mem_insert_of_mem hj
      have hdist := hsep j hj' i (Finset.mem_insert_self i s) (by rintro rfl; contradiction)
      exact (dslope_bound _ _ _ _ hδ hdist).trans
        (div_le_div_of_nonneg_right (by linarith [hsmall j hj']) hδ.le)
    have hgb (w : ℂ) (hw : ‖w‖ = R) : ‖dslope f (u i) w‖ ≤ 2 * (B + ε) / R := by
      have hdist : R / 2 ≤ ‖w - u i‖ := by linarith [norm_sub_norm_le w (u i)]
      refine (dslope_bound _ _ _ _ (by positivity) hdist).trans ?_
      rw [div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith [hbig w hw]) hR'.le
    have hrec := ih _ hg _ _ (by positivity) (by positivity)
      (fun j hj => hu j (Finset.mem_insert_of_mem hj))
      (fun j hj k hk => hsep j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
      hgs hgb
    have hdist : ‖z - u i‖ ≤ 2 * r := by linarith [norm_sub_le z (u i)]
    rw [Finset.card_insert_of_notMem hi]
    refine le_trans ?_ (step_bound hr hR hδ hδr hε s.card)
    calc
      ‖f z‖ = ‖(z - u i) • dslope f (u i) z + f (u i)‖ := by
        rw [sub_smul_dslope, sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by
        rw [norm_smul]
        exact add_le_add (mul_le_mul hdist hrec (norm_nonneg _) (by positivity)) hfi)

open Filter Real

private theorem exp_bound {A S L C K d : ℝ} {k : ℕ}
    (hA : 1 ≤ A) (hS : 1 ≤ S) (hd : 0 ≤ d) (hK : 0 < K)
    (hC : (3 * d + 4) * S ≤ C) (hk : (k : ℝ) = S * A) (hL : 2 * K + 2 ≤ L) :
    exp (K * A) * exp (-L) ^ k + exp (-C * (A * L)) * exp ((2 * d + 1) * L) ^ k ≤
      exp (-(S / 2) * (A * L)) := by
  have hA' : 0 ≤ A := by linarith
  have hS' : 0 ≤ S := by linarith
  have hL' : 0 ≤ L := by linarith
  have hleft : K * A + S * A * -L ≤ -(S / 2) * (A * L) - 1 := by
    linarith [mul_le_mul_of_nonneg_right hS (mul_nonneg hA' hL'),
      mul_le_mul_of_nonneg_right hL hA']
  have hright : -C * (A * L) + S * A * ((2 * d + 1) * L) ≤ -(S / 2) * (A * L) - 1 := by
    have hc : (2 * d + 2) * S ≤ C :=
      (mul_le_mul_of_nonneg_right (by linarith) hS').trans hC
    linarith [mul_le_mul_of_nonneg_right hc (mul_nonneg hA' hL'), mul_nonneg hK.le hA']
  rw [← exp_nat_mul, ← exp_nat_mul, hk, ← exp_add, ← exp_add]
  refine (add_le_add (exp_le_exp.mpr hleft) (exp_le_exp.mpr hright)).trans ?_
  rw [← two_mul, exp_sub, ← mul_div_assoc, div_le_iff₀ (exp_pos _), mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 1]) (exp_pos _).le

/-- Large-scale version with `(S * N)^d` interpolation nodes of separation
at least `δ / N^(d-1)`. The threshold for `N` is independent of the nodes
and of the entire function satisfying the two size assumptions. -/
theorem schwarz_eventually (d S : ℕ) (hd : 4 ≤ d) (hS : 1 ≤ S) (R δ K C : ℝ)
    (hR : 0 < R) (hδ : 0 < δ) (hK : 0 < K) (hC : (3 * d + 4 : ℝ) * (S : ℝ) ^ d ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ {ι : Type} [Fintype ι] (u : ι → ℂ) (f : ℂ → ℂ),
      Fintype.card ι = (S * N) ^ d → Differentiable ℂ f →
      (∀ i, ‖u i‖ ≤ R * N) →
      (∀ i j, i ≠ j → δ / (N : ℝ) ^ (d - 1) ≤ ‖u i - u j‖) →
      (∀ i, ‖f (u i)‖ ≤ exp (-C * ((N : ℝ) ^ d * log N))) →
      (∀ z, ‖z‖ = (N : ℝ) ^ (d - 1) → ‖f z‖ ≤ exp (K * (N : ℝ) ^ d)) →
      ∀ z, ‖z‖ ≤ R * N → ‖f z‖ ≤ exp (-((S : ℝ) ^ d / 2) * ((N : ℝ) ^ d * log N)) := by
  have hlim : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_ge_atTop 1, hlim.eventually_ge_atTop (4 * R),
    hlim.eventually_ge_atTop (δ / (2 * R)), hlim.eventually_ge_atTop (2 / δ),
    (tendsto_log_atTop.comp hlim).eventually_ge_atTop (2 * K + 2)] with N hN hrad hδR hδN hlog
  intro ι inst u f hcard hf hu hsep hsmall hbig z hz
  have hp : 0 < (N : ℝ) := by linarith
  have hr : 4 * (R * N) ≤ (N : ℝ) ^ (d - 1) := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hrad hp.le).trans
      (by rw [← sq]; exact pow_le_pow_right₀ hN (by omega))
  have hs : δ / (N : ℝ) ^ (d - 1) ≤ 2 * (R * N) := by
    refine (div_le_self hδ.le (one_le_pow₀ hN)).trans ?_
    rw [← mul_assoc, mul_comm _ (N : ℝ)]
    exact (div_le_iff₀ (by positivity : 0 < 2 * R)).mp hδR
  have hmain := schwarz Finset.univ u f hf (R * N) ((N : ℝ) ^ (d - 1))
    (δ / (N : ℝ) ^ (d - 1)) _ _ (by positivity) hr (by positivity) hs
    (exp_pos _).le (exp_pos _).le (fun i _ => hu i) (fun i _ j _ => hsep i j)
    (fun i _ => hsmall i) hbig z hz
  rw [Finset.card_univ, hcard] at hmain
  have hc : 4 * (R * N) / (N : ℝ) ^ (d - 1) ≤ exp (-log N) := by
    rw [exp_neg, exp_log hp, ← one_div, div_le_div_iff₀ (by positivity) hp, one_mul,
      ← mul_assoc]
    calc
      _ ≤ (N : ℝ) ^ 3 := by
        rw [pow_succ, sq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrad hp.le) hp.le
      _ ≤ _ := pow_le_pow_right₀ hN (by omega)
  have he : 2 * (N : ℝ) ^ (d - 1) / (δ / (N : ℝ) ^ (d - 1)) ≤
      exp ((2 * (d : ℝ) + 1) * log N) := by
    rw [show 2 * (d : ℝ) + 1 = ((2 * d + 1 : ℕ) : ℝ) by push_cast; rfl,
      exp_nat_mul, exp_log hp, div_div_eq_mul_div, mul_assoc, ← pow_add, mul_div_right_comm]
    exact (mul_le_mul_of_nonneg_right hδN (by positivity)).trans
      (by rw [← pow_succ']; exact pow_le_pow_right₀ hN (by omega))
  have hcard' : (((S * N) ^ d : ℕ) : ℝ) = (S : ℝ) ^ d * N ^ d := by
    rw [Nat.cast_pow, Nat.cast_mul, mul_pow]
  refine hmain.trans (le_trans ?_ (exp_bound (one_le_pow₀ hN)
    (one_le_pow₀ (by exact_mod_cast hS)) (Nat.cast_nonneg d) hK hC hcard' hlog))
  exact add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc _) (exp_pos _).le)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he _) (exp_pos _).le)

end A36.HalfRank
