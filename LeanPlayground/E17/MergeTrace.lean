module

public import LeanPlayground.E17.MergeLabel

/-! # Normalization of the coherent signal at each public label -/

@[expose] public noncomputable section
namespace E17.Merge
namespace Label
variable {d k : ℕ}

/-- Counting the two parts of a permutation. -/
theorem sum_split (hd : k < d) (τ : Labels d) (a b : ℝ) :
    (∑ x : Fin d, if (τ x).val < k then a else b) = k * a + ((d : ℝ) - k) * b := by
  rw [Equiv.sum_comp τ (fun i : Fin d => if i.val < k then a else b),
    Fin.sum_univ_eq_sum_range (fun i => if i < k then a else b),
    ← Finset.sum_range_add_sum_Ico _ hd.le]
  rw [Finset.sum_ite_of_true (fun i hi => Finset.mem_range.mp hi),
    Finset.sum_ite_of_false (fun i hi => not_lt.mpr (Finset.mem_Ico.mp hi).1)]
  simp [Nat.cast_sub hd.le]

theorem sum_except (y : Fin d) (f : Fin d → ℝ) :
    (∑ x, if x = y then 0 else f x) = (∑ x, f x) - f y := by
  have h (x : Fin d) : (if x = y then 0 else f x) =
      f x - (if x = y then f x else 0) := by split <;> simp
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem split_except (hd : k < d) (τ : Labels d) (y : Fin d) (hy : (τ y).val < k)
    (f : ℝ → ℝ) (r : ℝ) :
    (∑ x, if x = y then 0 else f (signal d k r x y τ)) =
      ((k : ℝ) - 1) * f (yes (frac d k) r / Real.sqrt (count d k)) +
        ((d : ℝ) - k) * f (no (frac d k) r / Real.sqrt (count d k)) := by
  rw [sum_except]
  simp only [signal, ite_eq_left hy, apply_ite (fun x : ℝ => x / Real.sqrt (count d k)),
    apply_ite f]
  rw [sum_split hd τ]
  ring

theorem norm {p r : ℝ} (hp : 0 < p) (hp' : p < 1) (hr : 0 < r) (hr' : r < 1) :
    p * yes p r ^ 2 + (1 - p) * no p r ^ 2 = 1 := by
  have hp1 := sub_pos.mpr hp'
  unfold yes no
  rw [div_pow, div_pow, Real.sq_sqrt hp.le, Real.sq_sqrt hp1.le,
    mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp1.ne']
  calc
    _ = ((Real.sqrt p)^2 + (Real.sqrt (1 - p))^2) *
        ((Real.sqrt (1 - r))^2 + (Real.sqrt r)^2) := by ring
    _ = 1 := by
      rw [Real.sq_sqrt hp.le, Real.sq_sqrt hp1.le, Real.sq_sqrt (sub_nonneg.mpr hr'.le),
        Real.sq_sqrt hr.le]
      ring

theorem totals (hk : 2 ≤ k) (hd : k < d) (a b : ℝ) :
    ((k : ℝ) - 1) * a + ((d : ℝ) - k) * b =
      ((d : ℝ) - 1) * (frac d k * a + (1 - frac d k) * b) := by
  have h : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have h' := sub_pos.mpr h
  unfold frac
  field_simp
  ring

theorem rate_lt_one (hk : 2 ≤ k) (hd : k < d) {r : ℝ}
    (hr' : r < ((d : ℝ) - 2) / (d - 1)) : r < 1 := by
  have h : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  exact hr'.trans ((div_lt_one (sub_pos.mpr h)).mpr (by linarith))

theorem sum_sq (hk : 2 ≤ k) (hd : k < d) {r : ℝ} (hr : 0 < r)
    (hr' : r < ((d : ℝ) - 2) / (d - 1)) (τ : Labels d) (y : Fin d) :
    (∑ x, if x = y then 0 else (signal d k r x y τ)^2) =
      if (τ y).val < k then ((d : ℝ) - 1) / count d k else 0 := by
  split
  next hy =>
    rw [split_except hd τ y hy (fun a => a^2), totals hk hd]
    obtain ⟨hp, hp'⟩ := frac_bounds hk hd
    rw [div_pow, div_pow, Real.sq_sqrt (count_pos hk hd).le, ← mul_div_assoc, ← mul_div_assoc,
      ← add_div, norm hp hp' hr (rate_lt_one hk hd hr'), ← mul_div_assoc, mul_one]
  next hy => simp [signal_miss _ _ _ _ _ _ hy]

end Label

open Label

theorem signal_trace {d k : ℕ} (hk : 2 ≤ k) (hd : k < d) {r : ℝ} (hr : 0 < r)
    (hr' : r < ((d : ℝ) - 2) / (d - 1)) (τ : Labels d) :
    (∑ x : Fin d, ∑ y : Fin d, if x = y then 0 else (signal d k r x y τ)^2) =
      (Fintype.card (Labels d) : ℝ)⁻¹ * ((d : ℝ) * (d - 1)) := by
  rw [Finset.sum_comm]
  simp_rw [sum_sq hk hd hr hr' τ]
  rw [sum_split hd τ, mul_zero, add_zero]
  have hk' : 0 < k := by omega
  have hd' : 0 < d := by omega
  have h : 0 < (Fintype.card (Labels d) : ℝ) := by positivity
  unfold count
  field_simp

end E17.Merge
