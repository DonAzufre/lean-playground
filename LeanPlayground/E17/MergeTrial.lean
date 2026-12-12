module

public import LeanPlayground.E17.Collect
public import LeanPlayground.E17.MergeFilter
public import LeanPlayground.E17.MergeTrace

/-!
# A local projection on one filtered antisymmetric pair

Both parties keep the first k coordinates in the order specified by the
label. If either projection fails they discard the pair. An arbitrary
auxiliary register is carried through both outcomes.
-/

@[expose] public noncomputable section
namespace E17.Merge

open Matrix
open scoped ComplexOrder

variable {d k : ℕ}

private def includeAt (hd : k < d) (τ : Equiv.Perm (Fin d)) (i : Fin k) : Fin d :=
  τ.symm (i.castLE hd.le)

private theorem includeAt_lt (hd : k < d) (τ : Equiv.Perm (Fin d)) (i : Fin k) :
    (τ (includeAt hd τ i)).val < k := by
  simp [includeAt]

/-- The outcome `none` retains the subspace. All other outcomes record a
single excluded coordinate and prepare the first basis state. -/
private def project (hk : 2 ≤ k) (hd : k < d) (τ : Equiv.Perm (Fin d)) :
    Option (Fin d) → Matrix (Fin k) (Fin d) ℂ
  | none => Matrix.of fun i x => if includeAt hd τ i = x then 1 else 0
  | some y => Matrix.of fun i x => if y = x then
      if (τ x).val < k then 0 else if i = ⟨0, by omega⟩ then 1 else 0
    else 0

private theorem project_complete (hk : 2 ≤ k) (hd : k < d) (τ : Equiv.Perm (Fin d)) :
    Complete (project hk hd τ) := by
  unfold Complete
  rw [Fintype.sum_option]
  ext x y
  rw [Matrix.add_apply, Matrix.sum_apply, Matrix.one_apply]
  by_cases hx : (τ x).val < k
  · let z : Fin k := ⟨(τ x).val, hx⟩
    have hz : includeAt hd τ z = x := τ.symm_apply_apply x
    have hiff (i : Fin k) : includeAt hd τ i = x ↔ i = z := by
      rw [← hz]
      simp [includeAt]
    simp [Matrix.mul_apply, project, hx, hiff, apply_ite (star : ℂ → ℂ)]
    rw [Finset.sum_eq_single z]
    · simp [hz]
    · intro j _ hj
      simp [hj]
    · simp
  · have hne (i : Fin k) : includeAt hd τ i ≠ x := by
      intro he
      exact hx (he ▸ includeAt_lt hd τ i)
    simp [Matrix.mul_apply, project, hx, hne, apply_ite (star : ℂ → ℂ), mul_ite]
    by_cases hxy : x = y
    · subst y
      simp [hx]
    · simp [hxy, Ne.symm hxy]

private theorem project_entry (hk : 2 ≤ k) (hd : k < d) (τ : Equiv.Perm (Fin d))
    (R : Bi (Fin d)) (x y : Fin k × Fin k) :
    act (project hk hd τ none) (project hk hd τ none) R x y =
      R (includeAt hd τ x.1, includeAt hd τ x.2) (includeAt hd τ y.1, includeAt hd τ y.2) := by
  simp [act, Matrix.mul_apply, Fintype.sum_prod_type, project,
    ite_mul, mul_ite, apply_ite (star : ℂ → ℂ)]

private theorem project_success (hk : 2 ≤ k) (hd : k < d) (τ : Equiv.Perm (Fin d))
    {w : Fin d × Fin d → ℝ} {a p : ℝ}
    (ha : a^2 * ((k:ℝ)*(k-1)) = p * ((d:ℝ)*(d-1)))
    (hw : ∀ x y : Fin d, (τ x).val < k → (τ y).val < k → w (x,y) = a) :
    act (project hk hd τ none) (project hk hd τ none) (filtered (rho d) w) = p • rho k := by
  have h (n : ℕ) (hn : 2 ≤ n) : (n : ℂ) * (n-1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega)))
  have eq : ((a*a : ℝ) : ℂ) * ((d:ℂ)*(d-1))⁻¹ = (p:ℂ) * ((k:ℂ)*(k-1))⁻¹ := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (h d (by omega)) (h k hk)]
    rw [← sq]
    exact_mod_cast ha
  ext x y
  rw [project_entry]
  simp only [filtered, rho, Matrix.of_apply, hw _ _ (includeAt_lt hd τ _) (includeAt_lt hd τ _),
    Matrix.smul_apply, Complex.real_smul, smul_eq_mul, ← mul_assoc, eq]
  simp [wedge, includeAt]

private theorem branch_trace (hd : 2 ≤ d) {w : Fin d × Fin d → ℝ} {m : ℝ}
    (hw : ∑ x : Fin d, ∑ y : Fin d, (if x = y then 0 else w (x,y)^2) =
      m * ((d:ℝ)*(d-1))) :
    (filtered (rho d) w).trace.re = m := by
  have hc : (d:ℝ) * (d-1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (sub_ne_zero.mpr (by exact_mod_cast (show d ≠ 1 by omega)))
  have diag (x y : Fin d) : (rho d (x,y) (x,y)).re * w (x,y)^2 =
      ((d:ℝ)*(d-1))⁻¹ * (if x = y then 0 else w (x,y)^2) := by
    by_cases he : x = y
    · simp [rho, wedge, he]
    · have eq : rho d (x,y) (x,y) = ((((d:ℝ)*(d-1))⁻¹ : ℝ) : ℂ) := by
        simp [rho, wedge, he]
      rw [eq, Complex.ofReal_re, ite_eq_right he]
  rw [trace_filtered, Fintype.sum_prod_type]
  simp only [diag, ← Finset.mul_sum, hw, mul_left_comm _ m, inv_mul_cancel₀ hc, mul_one]

private theorem run_project (hk : 2 ≤ k) (hd : k < d) (τ : Equiv.Perm (Fin d))
    {R : Bi (Fin d)} (hp : R.PosSemidef) {c p : ℝ}
    (ht : R.trace.re = c)
    (hs : act (project hk hd τ none) (project hk hd τ none) R = (c*p) • rho k)
    {J : Type} [Fintype J] [DecidableEq J] {T : Bi J} {l : ℕ} {u v : ℝ}
    (hu : Score l (par (rho k) T) u) (hv : Score l T v) :
    Score l (par R T) (c * (p * u + (1-p) * v)) := by
  let P := project hk hd τ
  let f (i j : Option (Fin d)) := (act (P i) (P j) R).trace.re * v +
    if i = none ∧ j = none then c*p*(u-v) else 0
  have hP : Complete P := project_complete hk hd τ
  have he : c * (p*u + (1-p)*v) = ∑ i, ∑ j, f i j := by
    have htr := congrArg Complex.re (sum_trace_act (B := fun _ => P) hP (fun _ => hP) R)
    simp only [Complex.re_sum, ht] at htr
    simp only [f, Finset.sum_add_distrib, ← Finset.sum_mul, htr]
    simp [Fintype.sum_option]
    ring
  rw [he]
  apply Score.round (s := f) (B := fun _ j => Matrix.kronecker (P j) (1 : Matrix J J ℂ))
    (hP.parId J) (fun _ => hP.parId J)
  intro i j
  have hid : act (1 : Matrix J J ℂ) (1 : Matrix J J ℂ) T = T := by
    simp [act, Matrix.kronecker]
  rw [act_par, hid]
  unfold f
  by_cases h : i = none ∧ j = none
  · rcases h with ⟨rfl, rfl⟩
    change act (P none) (P none) R = _ at hs
    have eq (x : ℝ) : par (x • rho k) T = x • par (rho k) T := by
      ext a b
      simp only [par, Matrix.of_apply, Matrix.smul_apply, smul_mul_assoc]
    rw [hs, eq, Matrix.trace_smul, trace_rho hk, Complex.smul_re, Complex.one_re, smul_eq_mul,
      ite_eq_left (And.intro rfl rfl)]
    convert hu.scale (c*p) using 1
    ring
  · rw [ite_eq_right h, add_zero]
    exact hv.discard _ (hp.mul_mul_conjTranspose_same (Matrix.kronecker (P i) (P j))).isHermitian

/-- For a public label, run the continuation on a new antisymmetric pair
when both projections succeed, and on the auxiliary register alone otherwise. -/
theorem trial {d k : ℕ} (hk : 2 ≤ k) (hd : k < d) {r : ℝ} (hr : 0 < r)
    (hr' : r < ((d:ℝ)-2)/(d-1)) (τ : Labels d)
    {J : Type} [Fintype J] [DecidableEq J] {T : Bi J} {l : ℕ} {u v : ℝ}
    (hu : Score l (par (rho k) T) u) (hv : Score l T v) :
    Score l (par (filtered (rho d) (fun xy => signal d k r xy.1 xy.2 τ)) T)
      ((Fintype.card (Labels d) : ℝ)⁻¹ *
        (Estimate.keepProb d k r * u + (1-Estimate.keepProb d k r) * v)) := by
  obtain ⟨a, ha, hw⟩ := signal_hit hk hd hr hr'
  refine run_project hk hd τ (filtered_psd (rho_psd (by omega)) _) ?_ ?_ hu hv
  · exact branch_trace (by omega) (signal_trace hk hd hr hr' τ)
  · exact project_success hk hd τ ha fun x y => hw x y τ

/-- The success probability is the first term of the two-outcome norm identity. -/
theorem keep_bounds {r : ℝ} (hk : 2 ≤ k) (hd : k < d) (hr : 0 < r)
    (hr' : r < ((d : ℝ) - 2) / (d - 1)) :
    0 < Estimate.keepProb d k r ∧ Estimate.keepProb d k r ≤ 1 := by
  obtain ⟨hp, hp'⟩ := Label.frac_bounds hk hd
  have hr1 := Label.rate_lt_one hk hd hr'
  have hq := sub_pos.mpr hp'
  have hs := sub_pos.mpr hr1
  change 0 < (Real.sqrt (Label.frac d k * (1-r)) + Real.sqrt ((1-Label.frac d k) * r))^2 ∧ _
  refine ⟨by positivity, ?_⟩
  have eq : Estimate.keepProb d k r = Label.frac d k * Label.yes (Label.frac d k) r ^ 2 := by
    rw [Label.yes, div_pow, Real.sq_sqrt hp.le, mul_div_cancel₀ _ hp.ne',
      ← Real.sqrt_mul hp.le, ← Real.sqrt_mul hq.le]
    rfl
  rw [eq]
  exact (le_add_of_nonneg_right (mul_nonneg hq.le (sq_nonneg _))).trans_eq
    (Label.norm hp hp' hr hr1)

theorem cost_nonneg {r : ℝ} (hd : 3 ≤ d) (hr : 0 < r)
    (hr' : r < ((d : ℝ) - 2) / (d - 1)) :
    0 ≤ Estimate.mergeCost d r := by
  have hr1 := Label.rate_lt_one (k := 2) le_rfl (by omega : 2 < d) hr'
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog : 0 ≤ Real.log (((d : ℝ) - 2) / r) :=
    Real.log_nonneg ((one_le_div hr).mpr (by linarith))
  have hlog' := Real.log_nonpos (sub_nonneg.mpr hr1.le) (sub_le_self 1 hr.le)
  exact div_nonneg (sub_nonneg.mpr
    ((mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr1.le) hlog').trans (mul_nonneg hr.le hlog)))
    (Real.log_nonneg (by norm_num))

end E17.Merge
