module

public import LeanPlayground.E17.RefineCount
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Product-vector decomposition of the type projector

For each empirical distribution, take square roots of its probabilities
and independently rotate each component through the roots of unity of
order m+2. Averaging with the inverse phase extracts exactly one histogram.
Doing this separately on both sides of a matrix entry gives a finite
decomposition with polynomial total absolute weight.
-/
@[expose] public noncomputable section
namespace E17.Refine

variable {m : ℕ}

private abbrev Phases (m : ℕ) := Qut → Fin (m+2)

private def root (m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / ((m+2 : ℕ) : ℂ))

private theorem primitive (m : ℕ) : IsPrimitiveRoot (root m) (m+2) :=
  Complex.isPrimitiveRoot_exp _ (by omega)

private theorem root_sum (a b : ℕ) (ha : a ≤ m+1) (hb : b ≤ m+1) :
    (∑ k : Fin (m+2), ((root m ^ k.val)^a / (root m ^ k.val)^b)) =
      if a = b then ((m+2 : ℕ) : ℂ) else 0 := by
  have hp := primitive m
  have hn := hp.ne_zero (by omega)
  have h : ∀ k : ℕ, (root m ^ k)^a / (root m ^ k)^b = (root m ^ a / root m ^ b)^k := by
    intro k
    rw [div_pow, ← pow_mul, ← pow_mul, pow_mul', pow_mul' (root m) k b]
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun k => (root m ^ a / root m ^ b)^k)]
  split
  · subst b
    simp [div_self (pow_ne_zero a hn)]
  · rename_i hab
    have hr : root m ^ a / root m ^ b ≠ 1 := fun he =>
      hab (hp.pow_inj (by omega) (by omega) ((div_eq_one_iff_eq (pow_ne_zero b hn)).mp he))
    rw [geom_sum_eq hr, div_pow, ← pow_mul, ← pow_mul, pow_mul', pow_mul' (root m) b,
      hp.pow_eq_one]
    simp

private def phase (x : Row m) (s : Phases m) : ℂ :=
  ∏ a, (root m ^ (s a).val) ^ count x a

private theorem phase_norm (x : Row m) (s : Phases m) : ‖phase x s‖ = 1 := by
  simp [phase, norm_prod, norm_pow, (primitive m).norm'_eq_one (by omega)]

private theorem phase_sum (x y : Row m) :
    (∑ s, phase y s / phase x s) =
      if count y = count x then (Fintype.card (Phases m) : ℂ) else 0 := by
  let f (a : Qut) (k : Fin (m+2)) := (root m ^ k.val)^count y a / (root m ^ k.val)^count x a
  rw [show (∑ s, phase y s / phase x s) = ∏ a, ∑ k, f a k by
    rw [Fintype.prod_sum (κ := fun _ => Fin (m+2)) f]
    simp only [f, Finset.prod_div_distrib, phase]]
  have h (a : Qut) : ∑ k, f a k =
      if count y a = count x a then ((m+2 : ℕ) : ℂ) else 0 :=
    root_sum _ _ (count_le y a) (count_le x a)
  simp only [h, Finset.prod_ite_zero, Finset.mem_univ, forall_const, ← funext_iff]
  simp [Phases]

private def prob (x : Row m) (a : Qut) : ℝ :=
  (count x a : ℝ) / ((m:ℝ)+1)

private def sphere (x : Row m) (s : Phases m) (a : Qut) : ℂ :=
  Real.sqrt (prob x a) * root m ^ (s a).val

private theorem sphere_unit (x : Row m) (s : Phases m) : sqLen (sphere x s) = 1 := by
  have hf (a : Qut) : star (sphere x s a) * sphere x s a = (prob x a : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', sphere, norm_mul, Complex.norm_of_nonneg
      (Real.sqrt_nonneg _), norm_pow, (primitive m).norm'_eq_one (by omega),
      one_pow, mul_one, ← Complex.ofReal_pow, Real.sq_sqrt (by unfold prob; positivity)]
  have h : ∑ a, prob x a = 1 := by
    simp only [prob, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, count_sum, Nat.cast_add,
      Nat.cast_one]
    exact mul_inv_cancel₀ (by positivity)
  simp only [sqLen, dotProduct, Pi.star_apply, hf, ← Complex.ofReal_sum, h, Complex.ofReal_re]

private def amp (x y : Row m) : ℝ :=
  ∏ i, Real.sqrt (prob x (y i))

private def factor (x : Row m) (s : Phases m) : ℂ :=
  (Fintype.card (Phases m) : ℂ)⁻¹ * (phase x s)⁻¹

private theorem weighted_sum (x y : Row m) :
    (∑ s, factor x s * ∏ i, sphere x s (y i)) =
      if count y = count x then (amp x x : ℂ) else 0 := by
  have h (s : Phases m) : (∏ i, sphere x s (y i)) = (amp x y : ℂ) * phase y s := by
    simp only [sphere, Finset.prod_mul_distrib, amp, Complex.ofReal_prod]
    rw [count_prod y (fun a => root m ^ (s a).val)]
    rfl
  have he (s : Phases m) : factor x s * (∏ i, sphere x s (y i)) =
      ((amp x y : ℂ) * (Fintype.card (Phases m) : ℂ)⁻¹) * (phase y s / phase x s) := by
    rw [h, factor, div_eq_mul_inv]
    ring
  simp only [he, ← Finset.mul_sum, phase_sum]
  split
  · rename_i hxy
    have hN : (Fintype.card (Phases m) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    rw [mul_assoc, inv_mul_cancel₀ hN, mul_one]
    simp only [amp, count_prod y (fun a => Real.sqrt (prob x a)),
      count_prod x (fun a => Real.sqrt (prob x a)), hxy]
  · exact mul_zero _

private abbrev Hist (m : ℕ) := Set.range (@count m)

private def row (h : Hist m) : Row m := Classical.choose h.property

private theorem row_count (h : Hist m) : count (row h) = h.val :=
  Classical.choose_spec h.property

private theorem hist_card (m : ℕ) : (Fintype.card (Hist m) : ℝ) ≤ ((m:ℝ)+2)^3 := by
  let f (h : Hist m) (a : Qut) : Fin (m+2) :=
    ⟨count (row h) a, Nat.lt_succ_of_le (count_le _ _)⟩
  have hf : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    rw [← row_count x, ← row_count y]
    exact funext fun a => congrArg Fin.val (congrFun e a)
  have h := Fintype.card_le_of_injective f hf
  simp only [Qut, Fintype.card_fun, Fintype.card_fin] at h
  exact_mod_cast h

private def coeff (x : Row m) : ℝ := (orbit x).card * (amp x x)^2

private def weight (x : Row m) (s t : Phases m) : ℂ :=
  (coeff x : ℂ)⁻¹ * factor x s * factor x t

private theorem factor_norm (x : Row m) : (∑ s, ‖factor x s‖) = 1 := by
  have hN : (Fintype.card (Phases m) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [factor, norm_mul, norm_inv, phase_norm, Complex.norm_natCast, inv_one,
    mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ hN

private theorem weight_sum (x : Row m) :
    (∑ s, ∑ t, ‖weight x s t‖) = (coeff x)⁻¹ := by
  have hc : 0 ≤ coeff x := by unfold coeff; positivity
  simp only [weight, norm_mul, norm_inv, Complex.norm_of_nonneg hc, ← Finset.mul_sum,
    factor_norm, mul_one]

private theorem weight_entry (a x y : Row m) (ha : 0 < coeff a) :
    (∑ s, ∑ t, weight a s t * (∏ i, sphere a s (x i)) * (∏ i, sphere a t (y i))) =
      if count x = count a then symProj m x y else 0 := by
  have he : (∑ s, ∑ t, weight a s t * (∏ i, sphere a s (x i)) * (∏ i, sphere a t (y i))) =
      (coeff a : ℂ)⁻¹ * ((∑ s, factor a s * ∏ i, sphere a s (x i)) *
        ∑ t, factor a t * ∏ i, sphere a t (y i)) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold weight
    ring
  rw [he, weighted_sum, weighted_sum]
  by_cases hx : count x = count a
  · have ho : orbit x = orbit a := by simp only [orbit, hx]
    simp only [symProj, Matrix.of_apply, hx, ho, ↓reduceIte]
    split
    · have hq : (amp a a : ℂ)^2 ≠ 0 := by
        have h : 0 < (amp a a)^2 := pos_of_mul_pos_right ha (Nat.cast_nonneg _)
        exact_mod_cast h.ne'
      rw [← sq, coeff, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow,
        mul_inv, inv_mul_cancel_right₀ hq]
    · simp
  · simp [hx]

private theorem hist_sum (x y : Row m) (hc : ∀ a : Row m, 0 < coeff a) :
    (∑ h : Hist m, ∑ s, ∑ t, weight (row h) s t *
      (∏ i, sphere (row h) s (x i)) * (∏ i, sphere (row h) t (y i))) =
      symProj m x y := by
  let h₀ : Hist m := Set.rangeFactorization count x
  have he (h : Hist m) : count x = count (row h) ↔ h₀ = h := by
    rw [row_count, Subtype.ext_iff]
    rfl
  simp only [weight_entry _ _ _ (hc _), he, Fintype.sum_ite_eq]

private theorem coeff_bound (x : Row m) :
    0 < coeff x ∧ (coeff x)⁻¹ ≤ ((m:ℝ)+2)^3 := by
  have h : 1 ≤ ((m:ℝ)+2)^3 * coeff x := by
    rw [coeff, amp, ← Finset.prod_pow, ← mul_assoc]
    have hp (a : Qut) : Real.sqrt (prob x a)^2 = prob x a :=
      Real.sq_sqrt (by unfold prob; positivity)
    simp only [hp]
    exact type_mass x
  have h₀ := pos_of_mul_pos_right (zero_lt_one.trans_le h) (by positivity)
  exact ⟨h₀, (inv_le_iff_one_le_mul₀ h₀).mpr h⟩

/-- A finite expansion into products of unit qutrit vectors, with total
absolute coefficient bounded by a polynomial in the number of registers. -/
theorem design (m : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (w : I → ℂ) (u v : I → Rep m → Qut → ℂ),
      (∀ i j, sqLen (u i j) = 1) ∧ (∀ i j, sqLen (v i j) = 1) ∧
      (∑ i, ‖w i‖) ≤ ((m:ℝ)+2)^6 ∧
      ∀ x y : Row m, symProj m x y =
        ∑ i, w i * (∏ j, u i j (x j)) * (∏ j, v i j (y j)) := by
  refine ⟨Hist m × Phases m × Phases m, inferInstance,
    fun i => weight (row i.1) i.2.1 i.2.2,
    fun i _ => sphere (row i.1) i.2.1,
    fun i _ => sphere (row i.1) i.2.2,
    fun _ _ => sphere_unit _ _, fun _ _ => sphere_unit _ _, ?_, ?_⟩
  · simp only [Fintype.sum_prod_type, weight_sum]
    calc
      _ ≤ ∑ _ : Hist m, ((m:ℝ)+2)^3 := Finset.sum_le_sum fun _ _ => (coeff_bound _).2
      _ = (Fintype.card (Hist m) : ℝ) * ((m:ℝ)+2)^3 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ((m:ℝ)+2)^3 * ((m:ℝ)+2)^3 :=
        mul_le_mul_of_nonneg_right (hist_card m) (by positivity)
      _ = _ := by ring
  · intro x y
    simp only [Fintype.sum_prod_type]
    exact (hist_sum x y fun a => (coeff_bound a).1).symm

end E17.Refine
