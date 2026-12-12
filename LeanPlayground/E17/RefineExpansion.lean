module

public import LeanPlayground.E17.RefineTensor

/-!
# Bounding a replicated test by its product expansion

A local expansion is reused at every site. Regrouping by replica
produces two product overlaps per replica, so the coefficient cost
is paid only once per site.
-/

@[expose] public noncomputable section
namespace E17.Refine
open Matrix

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] {n : ℕ}

omit [Fintype ι] [DecidableEq ι] in
private theorem entry (A : Op (ι → Qut)) (x y : ι → word 3 n) :
    ampl A n x y = ∏ t, A (fun j => Merge.letters (x j) t) (fun j => Merge.letters (y j) t) := by
  induction n with
  | zero => simp [ampl]
  | succ n ih =>
    rw [ampl, Matrix.of_apply, Fin.prod_univ_succ, ih]
    rfl

private def bundle (u : I → ι → Qut → ℂ) (s : Fin n → I) (x : ι → word 3 n) : ℂ :=
  ∏ j, pure (fun t => u (s t) j) (x j)

omit [DecidableEq ι] [Fintype I] in
private theorem regroup (u : I → ι → Qut → ℂ) (s : Fin n → I) (x : ι → word 3 n) :
    (∏ t, ∏ j, u (s t) j (Merge.letters (x j) t)) = bundle u s x :=
  Finset.prod_comm

omit [DecidableEq ι] in
private theorem expand (A : Op (ι → Qut)) (w : I → ℂ) (u v : I → ι → Qut → ℂ)
    (ha : ∀ x y, A x y = ∑ i, w i * (∏ j, u i j (x j)) * (∏ j, v i j (y j)))
    (x y : ι → word 3 n) :
    ampl A n x y = ∑ s : Fin n → I, (∏ t, w (s t)) * bundle u s x * bundle v s y := by
  rw [entry]
  simp only [ha, Fintype.prod_sum (κ := fun _ : Fin n => I), Finset.prod_mul_distrib, regroup]

omit [Fintype I] in
private theorem bundle_dot (u : I → ι → Qut → ℂ) (s : Fin n → I) (z : word 3 n → ℂ) :
    bundle u s ⬝ᵥ repVec z = ∏ j, pure (fun t => u (s t) j) ⬝ᵥ z := by
  simp only [dotProduct, bundle, repVec, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : ι => word 3 n)
    (fun j x => pure (fun t => u (s t) j) x * z x)).symm

private theorem expansion (A : Op (ι → Qut)) (w : I → ℂ) (u v : I → ι → Qut → ℂ)
    (ha : ∀ x y, A x y = ∑ i, w i * (∏ j, u i j (x j)) * (∏ j, v i j (y j)))
    (z : word 3 n → ℂ) :
    star (repVec z) ⬝ᵥ (ampl A n *ᵥ repVec z) =
      ∑ s : Fin n → I, (∏ t, w (s t)) *
        ∏ j, ((pure (fun t => u (s t) j) ⬝ᵥ star z) * (pure (fun t => v (s t) j) ⬝ᵥ z)) := by
  have hmat : ampl A n =
      ∑ s : Fin n → I, (∏ t, w (s t)) • vecMulVec (bundle u s) (bundle v s) := by
    ext x y
    simpa only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, mul_assoc]
      using expand A w u v ha x y
  have hs : star (repVec (ι := ι) z) = repVec (star z) := by
    funext x
    simp [repVec]
  rw [hmat, hs, sum_mulVec, dotProduct_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Matrix.smul_mulVec, vecMulVec_mulVec, dotProduct_smul, dotProduct_smul,
    dotProduct_comm (repVec (star z)), bundle_dot, bundle_dot, Finset.prod_mul_distrib]
  rfl

private theorem both (z : word 3 n → ℂ) (hz : sqLen z = 1) (hs : small z)
    (u v : Fin n → Qut → ℂ) (hu : ∀ t, sqLen (u t) = 1) (hv : ∀ t, sqLen (v t) = 1) :
    ‖(pure u ⬝ᵥ star z) * (pure v ⬝ᵥ z)‖ ≤ (17/18:ℝ)^n := by
  have h₁ := hs u hu
  have h₂ := hs (fun t => star (v t)) (by
    intro t
    rw [sqLen, star_star, dotProduct_comm]
    exact hv t)
  have hconj : star (pure (fun t => star (v t))) = pure v := by
    funext x
    simp [pure]
  rw [hz, mul_one] at h₁
  rw [hconj, hz, mul_one] at h₂
  rw [dotProduct_star, norm_mul, norm_star, dotProduct_comm z]
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    (by rw [mul_pow, sq ((17/18:ℝ)^n)]; exact mul_le_mul h₁ h₂ (sq_nonneg _) (by positivity))

theorem expansion_bound (A : Op (ι → Qut)) (w : I → ℂ) (u v : I → ι → Qut → ℂ)
    (hu : ∀ i j, sqLen (u i j) = 1) (hv : ∀ i j, sqLen (v i j) = 1)
    (ha : ∀ x y, A x y = ∑ i, w i * (∏ j, u i j (x j)) * (∏ j, v i j (y j)))
    (z : word 3 n → ℂ) (hz : sqLen z = 1) (hs : small z) :
    test A z ≤ ((∑ i, ‖w i‖) * (17/18:ℝ)^(Fintype.card ι)) ^ n := by
  rw [test, expansion A w u v ha]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  have hsum : ((∑ i, ‖w i‖) * (17/18:ℝ)^(Fintype.card ι)) ^ n =
      ∑ s : Fin n → I, (∏ t, ‖w (s t)‖) * ∏ _ : ι, (17/18:ℝ)^n := by
    rw [mul_pow, ← Finset.sum_mul,
      ← Fintype.prod_sum (κ := fun _ : Fin n => I) (fun _ i => ‖w i‖)]
    simp [← pow_mul, mul_comm]
  rw [hsum]
  apply Finset.sum_le_sum
  intro s _
  rw [norm_mul, norm_prod, norm_prod]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ =>
      both z hz hs _ _ (fun t => hu (s t) j) (fun t => hv (s t) j))) (by positivity)

end E17.Refine
