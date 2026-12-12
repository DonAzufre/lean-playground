module

public import LeanPlayground.E17.RefineMix

/-!
# Quantitative convergence of the exchange process

Subtract the uniform vector of each orbit from a coordinate vector. The
remainder has squared norm at most one, so repeated contraction controls
the sum of squared errors in each column. Cauchy–Schwarz over all
entries converts this bound into a bound on the sum of their norms.
-/

@[expose] public noncomputable section
namespace E17.Refine
open Matrix

variable {m : ℕ}

private theorem sym_entry (x y : Row m) :
    symProj m x y = if count x = count y then ((orbit y).card : ℂ)⁻¹ else 0 := by
  by_cases h : count x = count y
  · simp [symProj, orbit, h]
  · simp [symProj, h, Ne.symm h]

private def centered (y : Row m) : Row m → ℂ :=
  Pi.single y 1 - (symProj m).col y

private theorem centered_zero (x y : Row m) : ∑ z ∈ orbit x, centered y z = 0 := by
  have hp : 0 < (orbit y).card :=
    Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, rfl⟩⟩
  have he (z : Row m) (hz : z ∈ orbit x) : symProj m z y =
      if count x = count y then ((orbit y).card : ℂ)⁻¹ else 0 := by
    rw [sym_entry, (Finset.mem_filter.mp hz).2]
  simp only [centered, Pi.sub_apply, Pi.single_apply, col_apply, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul]
  by_cases h : count x = count y
  · have hn : ((orbit y).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    simp [orbit, h, mul_inv_cancel₀, show ((Finset.univ.filter
      fun z : Row m => count z = count y).card : ℂ) ≠ 0 from hn]
  · simp [h, orbit, Ne.symm h]

private theorem centered_energy (y : Row m) : energy (centered y) ≤ 1 := by
  have orth : star (centered y) ⬝ᵥ (symProj m).col y = 0 := by
    simp only [dotProduct, Pi.star_apply, col_apply, sym_entry, mul_ite, mul_zero,
      ← Finset.sum_filter, ← Finset.sum_mul, ← star_sum]
    rw [← orbit, centered_zero, star_zero, zero_mul]
  have en (v : Row m → ℂ) : energy v = (star v ⬝ᵥ v).re := by
    simp only [energy, dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]
  have eq : star (centered y) ⬝ᵥ centered y = star (centered y) ⬝ᵥ Pi.single y 1 := by
    change star (centered y) ⬝ᵥ (Pi.single y 1 - (symProj m).col y) = _
    rw [dotProduct_sub, orth, sub_zero]
  rw [en, eq, dotProduct_single, mul_one, Pi.star_apply, Complex.star_def, Complex.conj_re]
  simp only [centered, Pi.sub_apply, Pi.single_apply, col_apply, sym_entry, ↓reduceIte,
    Complex.sub_re, Complex.one_re, Complex.inv_re, Complex.natCast_re]
  exact sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _))

private theorem sweep_fixes (is : List (Fin m)) (y : Row m) :
    sweep is *ᵥ (symProj m).col y = (symProj m).col y := by
  induction is with
  | nil => simp [sweep]
  | cons i is ih =>
    rw [sweep_cons, ← mulVec_mulVec, ih]
    funext x
    simp only [layer_apply, col_apply, sym_entry, count_exch]
    ring

private theorem sweep_entry (is : List (Fin m)) (n : ℕ) (x y : Row m) :
    (sweep is ^ n *ᵥ centered y) x = (sweep is ^ n) x y - symProj m x y := by
  have fixed : sweep is ^ n *ᵥ (symProj m).col y = (symProj m).col y := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ← mulVec_mulVec, ih, sweep_fixes]
  rw [centered, mulVec_sub, fixed, mulVec_single_one]
  rfl

private theorem column_bound (is : List (Fin m))
    (h : ∀ u : Row m → ℂ, (∀ x, ∑ y ∈ orbit x, u y = 0) →
      energy (sweep is *ᵥ u) ≤ (1 - 1/4000) * energy u)
    (n : ℕ) (y : Row m) :
    ∑ x, ‖(sweep is ^ n) x y - symProj m x y‖ ^ 2 ≤ (1 - 1/4000 : ℝ) ^ n := by
  have he : energy (sweep is ^ n *ᵥ centered y) ≤ (1 - 1/4000 : ℝ) ^ n := by
    induction n with
    | zero => simpa using centered_energy y
    | succ n ih =>
      rw [pow_succ', ← mulVec_mulVec, pow_succ']
      exact (h _ (fun z => by rw [powers_sum, centered_zero])).trans
        (mul_le_mul_of_nonneg_left ih (by norm_num))
  simpa only [energy, sweep_entry] using he

theorem speed {m k : ℕ}
    (h : ∀ u : Row m → ℂ, (∀ x, ∑ y ∈ orbit x, u y = 0) →
      energy (((mixer m)ᴴ * mixer m) *ᵥ u) ≤ (1 - 1/4000) * energy u)
    (hs : ((3 : ℝ) ^ (m + 1)) ^ 3 * (1 - 1/4000 : ℝ) ^ (2 ^ k : ℕ) ≤ 1) :
    ∑ p : Row m × Row m, ‖(((mixer m)ᴴ * mixer m) ^ (2 ^ k : ℕ)) p.1 p.2 -
      symProj m p.1 p.2‖ ≤ 1 := by
  rw [sweep_mixer] at h ⊢
  let is := (List.finRange m).reverse ++ List.finRange m
  let err (p : Row m × Row m) := ‖(sweep is ^ (2 ^ k : ℕ)) p.1 p.2 - symProj m p.1 p.2‖
  have card : (Fintype.card (Row m) : ℝ) = 3 ^ (m+1) := by
    simp only [Row, Rep, Qut, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat]
  have hcol : ∑ p, err p ^ 2 ≤ (3:ℝ) ^ (m+1) * (1 - 1/4000 : ℝ) ^ (2 ^ k : ℕ) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hc := Finset.sum_le_sum (s := Finset.univ) fun y _ => column_bound is h (2 ^ k) y
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card] using hc
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) err
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    nsmul_eq_mul, mul_one, Nat.cast_mul, card] at hc
  change ∑ p, err p ≤ 1
  rw [← sq_le_sq₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) zero_le_one, one_pow]
  apply hc.trans
  apply le_trans (mul_le_mul_of_nonneg_left hcol (by positivity))
  rw [← mul_assoc, ← sq, ← pow_succ]
  exact hs

end E17.Refine
