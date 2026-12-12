module

public import LeanPlayground.A36.Spectrum
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.Niven
public import Mathlib.Tactic.Ring

/-!
# Incommensurable spectral gaps on a cycle

If both relative phases at frequencies `k` and `2k` have finite order, then
the two spectral gaps have rational ratio. The double-angle identity and
Niven's theorem contradict this whenever the reduced denominator of `2k/n`
exceeds three. No uniform-mixing hypothesis enters this obstruction.
-/

@[expose] public section

namespace A36

open Real

variable {n : ℕ} {t : ℝ}

/-- A finite-order relative phase makes the elapsed angle a rational number of turns. -/
theorem rational_turns_of_ratio {a b : ZMod n}
    (h : IsOfFinOrder (phase t a / phase t b)) :
    ∃ p : ℚ, t * eigenvalue a - t * eigenvalue b = (p : ℝ) * (2 * π) := by
  obtain ⟨m, hm, hpow⟩ := h.exists_pow_eq_one
  unfold phase at hpow
  rw [← Complex.exp_sub, ← sub_mul, ← Complex.ofReal_sub, ← Complex.exp_nat_mul,
    ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul] at hpow
  have hcos := congrArg Complex.re hpow
  rw [Complex.exp_ofReal_mul_I_re, Complex.one_re, Real.cos_eq_one_iff] at hcos
  obtain ⟨j, hj⟩ := hcos
  refine ⟨(j : ℚ) / m, ?_⟩
  push_cast
  rw [div_mul_eq_mul_div₀, eq_div_iff (Nat.cast_ne_zero.mpr hm.ne'), hj, mul_comm]

/-- Any three frequencies with an irrational gap ratio rule out simultaneous torsion. -/
theorem not_both_ratios_of_irrational {a b c : ZMod n} (ht : t ≠ 0)
    (hirr : Irrational ((eigenvalue a - eigenvalue c) / (eigenvalue a - eigenvalue b))) :
    ¬ (IsOfFinOrder (phase t a / phase t b) ∧ IsOfFinOrder (phase t a / phase t c)) := by
  rintro ⟨hb, hc⟩
  obtain ⟨p, hp⟩ := rational_turns_of_ratio hb
  obtain ⟨q, hq⟩ := rational_turns_of_ratio hc
  apply hirr.ne_rat (q / p)
  rw [Rat.cast_div, ← mul_div_mul_left _ _ ht, mul_sub, mul_sub, hp, hq,
    mul_div_mul_right _ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]

variable [NeZero n]

/-- Evaluating a frequency before reduction modulo `n` gives the same eigenvalue. -/
private theorem eigenvalue_unreduced (k : ℕ) :
    eigenvalue (k : ZMod n) = 2 * Real.cos (2 * π * k / n) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have harg : 2 * π * (k : ℝ) / n =
      2 * π * ↑(k % n) / n + ↑(k / n) * (2 * π) := by
    have hk := congrArg (fun x : ℕ => (x : ℝ)) (Nat.mod_add_div k n)
    simp only [Nat.cast_add, Nat.cast_mul] at hk
    rw [← hk, mul_add, add_div, mul_left_comm (2 * π) (n : ℝ),
      mul_div_cancel_left₀ _ hn, mul_comm (2 * π) (↑(k / n) : ℝ)]
  rw [eigenvalue, ZMod.val_natCast, harg, Real.cos_add_nat_mul_two_pi]

/-- The gap ratio is `2 (1 + cos θ)`, where `θ = 2πk/n`. -/
theorem irrational_gap_ratio (k : ℕ) (hd : 3 < (2 * (k : ℚ) / n).den) :
    Irrational ((eigenvalue (0 : ZMod n) - eigenvalue ((2 * k : ℕ) : ZMod n)) /
      (eigenvalue (0 : ZMod n) - eigenvalue (k : ZMod n))) := by
  let θ := 2 * π * k / n
  have h : Irrational (Real.cos θ) := by
    have hθ : θ = ((2 * (k : ℚ) / n : ℚ) : ℝ) * π := by
      unfold θ
      push_cast
      ring
    rw [hθ]
    exact irrational_cos_rat_mul_pi hd
  have hne : 2 - 2 * Real.cos θ ≠ 0 := by
    rw [show 2 - 2 * Real.cos θ = 2 * (1 - Real.cos θ) by ring]
    exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr h.ne_one.symm)
  have hdouble : 2 * π * ↑(2 * k : ℕ) / n = 2 * θ := by
    unfold θ
    push_cast
    ring
  have hzero : eigenvalue (0 : ZMod n) = 2 := by simp [eigenvalue]
  rw [hzero, eigenvalue_unreduced, eigenvalue_unreduced, hdouble, Real.cos_two_mul]
  have hratio : (2 - 2 * (2 * Real.cos θ ^ 2 - 1)) / (2 - 2 * Real.cos θ) =
      2 * (1 + Real.cos θ) := (div_eq_iff hne).mpr (by ring)
  rw [hratio]
  simpa using (h.natCast_add 1).natCast_mul (show (2 : ℕ) ≠ 0 by decide)

/-- A nonzero time cannot produce roots of unity in both relative phases. -/
theorem not_both_ratios (k : ℕ) (hd : 3 < (2 * (k : ℚ) / n).den) (ht : t ≠ 0) :
    ¬ (IsOfFinOrder (phase t (0 : ZMod n) / phase t (k : ZMod n)) ∧
      IsOfFinOrder (phase t (0 : ZMod n) / phase t ((2 * k : ℕ) : ZMod n))) :=
  not_both_ratios_of_irrational ht (irrational_gap_ratio k hd)

/-- A length of five or at least seven gives a non-exceptional angle in Niven's theorem. -/
theorem denominator_two_gt_three {d : ℕ} (hd : d = 5 ∨ 7 ≤ d) :
    3 < (2 / (d : ℚ)).den := by
  rcases hd with rfl | hd
  · decide +kernel
  -- Since (2/d) * (1/2) = 1/d, the denominator of 2/d is at least d/2.
  have hdvd := Rat.mul_den_dvd (2 / (d : ℚ)) (2 : ℚ)⁻¹
  rw [show 2 / (d : ℚ) * 2⁻¹ = (d : ℚ)⁻¹ by ring,
    Rat.inv_natCast_den_of_pos (by omega), Rat.inv_ofNat_den] at hdvd
  have hpos := Rat.den_pos (2 / (d : ℚ))
  have := Nat.le_of_dvd (by omega) hdvd
  omega

/-- On `C_(d*m)` the stride `m` reads the same eigenvalues as stride one on `C_d`. -/
theorem not_both_ratios_stride {d m : ℕ} [NeZero d] [NeZero m]
    (hd : d = 5 ∨ 7 ≤ d) (ht : t ≠ 0) :
    ¬ (IsOfFinOrder (phase t (0 : ZMod (d * m)) / phase t (m : ZMod (d * m))) ∧
      IsOfFinOrder (phase t (0 : ZMod (d * m)) / phase t ((2 * m : ℕ) : ZMod (d * m)))) := by
  apply not_both_ratios m _ ht
  rw [Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (NeZero.ne m))]
  exact denominator_two_gt_three hd

/-- The two ratios proposed for `C₂₅` cannot simultaneously be roots of unity. -/
theorem not_both_ratios25 (ht : t ≠ 0) :
    ¬ (IsOfFinOrder (phase t (0 : ZMod 25) / phase t (5 : ZMod 25)) ∧
      IsOfFinOrder (phase t (0 : ZMod 25) / phase t (10 : ZMod 25))) := by
  simpa using not_both_ratios (n := 25) 5 (by decide +kernel) ht

/-- In particular the three phases cannot agree, even after a common rotation. -/
theorem not_coincident25 (ht : t ≠ 0) :
    ¬ (phase t (0 : ZMod 25) = phase t (5 : ZMod 25) ∧
      phase t (0 : ZMod 25) = phase t (10 : ZMod 25)) := by
  rintro ⟨h5, h10⟩
  apply not_both_ratios25 ht
  have hz : phase t (0 : ZMod 25) ≠ 0 := Complex.exp_ne_zero _
  rw [← h5, ← h10, div_self hz]
  exact ⟨IsOfFinOrder.one, IsOfFinOrder.one⟩

/-- The same obstruction also applies at frequencies one and two on `C₂₁`. -/
theorem not_both_ratios21 (ht : t ≠ 0) :
    ¬ (IsOfFinOrder (phase t (0 : ZMod 21) / phase t (1 : ZMod 21)) ∧
      IsOfFinOrder (phase t (0 : ZMod 21) / phase t (2 : ZMod 21))) := by
  simpa using not_both_ratios (n := 21) 1 (by decide +kernel) ht

end A36
