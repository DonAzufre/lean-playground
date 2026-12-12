module

public import LeanPlayground.E17.MergeTrace

/-!
# Gram matrix of the subset signals

Permutation invariance at a fixed side symbol forces a common diagonal
and a common off-diagonal. The trace and the squared norm of the sum of
the signals then determine both entries.
-/

@[expose] public noncomputable section
namespace E17.Merge
open Label

variable {d k : ℕ} {r : ℝ}

private theorem mean {p : ℝ} (hp : 0 < p) (hp' : p < 1) (r : ℝ) :
    p * yes p r + (1 - p) * no p r = Real.sqrt (1-r) := by
  have hp1 := sub_pos.mpr hp'
  have h (a t : ℝ) (ha : 0 < a) : a * (t / Real.sqrt a) = Real.sqrt a * t := by
    rw [← mul_div_assoc, div_eq_iff (Real.sqrt_pos_of_pos ha).ne',
      mul_right_comm, ← sq, Real.sq_sqrt ha.le]
  unfold yes no
  rw [h _ _ hp, h _ _ hp1]
  calc
    _ = ((Real.sqrt p)^2 + (Real.sqrt (1-p))^2) * Real.sqrt (1-r) := by ring
    _ = _ := by rw [Real.sq_sqrt hp.le, Real.sq_sqrt hp1.le]; ring

private theorem sq_sum (hk : 2 ≤ k) (hd : k < d) (hr' : r < ((d : ℝ)-2)/(d-1))
    (τ : Labels d) (y : Fin d) :
    (∑ x, if x = y then 0 else signal d k r x y τ)^2 =
      if (τ y).val < k then ((d : ℝ) - 1)^2 * (1-r) / count d k else 0 := by
  split
  next hy =>
    rw [split_except hd τ y hy (fun a => a), totals hk hd]
    obtain ⟨hp, hp'⟩ := frac_bounds hk hd
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, mean hp hp' r, ← mul_div_assoc,
      div_pow, mul_pow, Real.sq_sqrt (count_pos hk hd).le,
      Real.sq_sqrt (sub_nonneg.mpr (rate_lt_one hk hd hr').le)]
  next hy => simp [signal_miss _ _ _ _ _ _ hy]

private theorem average_labels (hk : 2 ≤ k) (hd : k < d) (y : Fin d) (c : ℝ) :
    (∑ τ : Labels d, if (τ y).val < k then c / count d k else 0) = c := by
  let f (x : Fin d) (τ : Labels d) : ℝ := if (τ x).val < k then c / count d k else 0
  have he (x : Fin d) : ∑ τ, f x τ = ∑ τ, f y τ := by
    apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap x y : Labels d))
    intro τ
    simp [f, Equiv.Perm.mul_apply]
  have hk' : 0 < k := by omega
  have hd' : 0 < d := by omega
  have ht : 0 < (Fintype.card (Labels d) : ℝ) := by positivity
  change (∑ τ, f y τ) = c
  apply mul_left_cancel₀ (by positivity : (d : ℝ) ≠ 0)
  calc
    _ = ∑ x : Fin d, ∑ τ, f x τ := by simp_rw [he]; simp
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [f, sum_split hd, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      unfold count
      field_simp

private theorem swap_sums {I : Type} [Fintype I] (y : Fin d) (f : Fin d → I → ℝ) :
    (∑ x, if x = y then 0 else ∑ i, f x i) =
      ∑ i, ∑ x, if x = y then 0 else f x i := by
  simp_rw [sum_except]
  rw [Finset.sum_sub_distrib, Finset.sum_comm]

private theorem diag_sum (hk : 2 ≤ k) (hd : k < d) (hr : 0 < r)
    (hr' : r < ((d : ℝ)-2)/(d-1)) (y : Fin d) :
    (∑ x, if x = y then 0 else signal d k r x y ⬝ᵥ signal d k r x y) = (d : ℝ) - 1 := by
  simp only [dotProduct, ← sq]
  rw [swap_sums]
  simp_rw [sum_sq hk hd hr hr' _ y]
  exact average_labels hk hd y _

private theorem total_sum (hk : 2 ≤ k) (hd : k < d)
    (hr' : r < ((d : ℝ)-2)/(d-1)) (y : Fin d) :
    (∑ x, if x = y then 0 else ∑ z, if z = y then 0 else
      signal d k r x y ⬝ᵥ signal d k r z y) = ((d : ℝ) - 1)^2 * (1-r) := by
  have h (τ : Labels d) :
      (∑ x, if x = y then 0 else ∑ z, if z = y then 0 else
        signal d k r x y τ * signal d k r z y τ) =
        (∑ x, if x = y then 0 else signal d k r x y τ)^2 := by
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x = y <;> simp [hx, Finset.mul_sum, mul_ite]
  simp only [dotProduct]
  simp_rw [swap_sums y (I := Labels d), h, sq_sum hk hd hr' _ y]
  exact average_labels hk hd y _

private theorem symmetric_sum (x y : Fin d) (hx : x ≠ y) (f : Fin d → ℝ)
    (hf : ∀ σ : Labels d, σ y = y → ∀ u, f (σ u) = f u) :
    (∑ u, if u = y then 0 else f u) = ((d : ℝ)-1) * f x := by
  have h (u : Fin d) : (if u = y then 0 else f u) = (if u = y then 0 else f x) := by
    split
    · rfl
    next hu =>
      simpa only [Equiv.swap_apply_left] using
        hf (Equiv.swap x u) (Equiv.swap_apply_of_ne_of_ne hx.symm (Ne.symm hu)) x
  simp only [h, sum_except, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem symmetric_pair (x y z : Fin d) (hx : x ≠ y) (hz : z ≠ y) (hxz : x ≠ z)
    (g : Fin d → Fin d → ℝ)
    (hg : ∀ σ : Labels d, σ y = y → ∀ u v, g (σ u) (σ v) = g u v) :
    (∑ u, if u = y then 0 else ∑ v, if v = y then 0 else g u v) =
      ((d : ℝ) - 1) * (g x x + ((d : ℝ) - 2) * g x z) := by
  rw [symmetric_sum x y hx]
  · have h (v : Fin d) : (if v = y then 0 else g x v) = (if v = y then 0 else g x z) +
        (if v = x then g x x - g x z else 0) := by
      by_cases hv : v = y
      · simp [hv, hx.symm]
      by_cases hvx : v = x
      · simp [hvx, hx]
      have he := hg (Equiv.swap z v) (Equiv.swap_apply_of_ne_of_ne hz.symm (Ne.symm hv)) x z
      simpa [hv, hvx, Equiv.swap_apply_of_ne_of_ne hxz (Ne.symm hvx)] using he
    simp only [h, Finset.sum_add_distrib, sum_except, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  · intro σ hy u
    symm
    apply Fintype.sum_equiv σ
    intro v
    have he : σ v = y ↔ v = y := by
      simpa only [hy] using (σ.injective.eq_iff (a := v) (b := y))
    simp only [hg σ hy, he]

theorem signal_gram (hk : 2 ≤ k) (hd : k < d) (hr : 0 < r)
    (hr' : r < ((d : ℝ)-2)/(d-1)) :
    ∀ x y z : Fin d, x ≠ y → z ≠ y →
      signal d k r x y ⬝ᵥ signal d k r z y =
        if x = z then 1 else 1 - ((d : ℝ)-1)*r/(d-2) := by
  intro x y z hx hz
  let g (u v : Fin d) := signal d k r u y ⬝ᵥ signal d k r v y
  have hg (σ : Labels d) (hy : σ y = y) (u v : Fin d) : g (σ u) (σ v) = g u v := by
    unfold g dotProduct
    apply Fintype.sum_equiv (Equiv.mulRight σ)
    intro τ
    change _ = signal d k r u y (τ * σ) * signal d k r v y (τ * σ)
    simp only [signal, Equiv.Perm.mul_apply, hy]
    rfl
  have h : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  have h1 : 0 < (d : ℝ) - 1 := by linarith
  have h2 : 0 < (d : ℝ) - 2 := by linarith
  have hdiag : g x x = 1 := by
    apply mul_left_cancel₀ h1.ne'
    rw [← symmetric_sum x y hx (fun u => g u u) (fun σ hy u => hg σ hy u u), mul_one]
    exact diag_sum hk hd hr hr' y
  split
  next hxz => subst z; exact hdiag
  next hxz =>
    have he := (symmetric_pair x y z hx hz hxz g hg).symm.trans (total_sum hk hd hr' y)
    rw [hdiag, sq, mul_assoc] at he
    have he' := mul_left_cancel₀ h1.ne' he
    change g x z = _
    apply mul_right_cancel₀ h2.ne'
    rw [sub_mul, div_mul_cancel₀ _ h2.ne']
    linarith only [he']

end E17.Merge
