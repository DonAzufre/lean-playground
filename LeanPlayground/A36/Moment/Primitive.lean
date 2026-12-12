module

public import LeanPlayground.A36.Flags.OrbitEnergy
public import LeanPlayground.A36.Ramanujan.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primitive Fourier energy and the averaged second moment

Group spatial pairs by their difference. Averaging the pair counts over
unit dilations introduces the normalized Ramanujan kernel. At a nonzero
difference each primitive mode loses at least seven eighths of its weight.
-/

@[expose] public noncomputable section

namespace A36.Moment

open Finset Flags ThreePrime Ramanujan
open scoped ComplexConjugate

variable {n : ℕ} [NeZero n]

private def power (S : Finset (ZMod n)) (k : ZMod n) : ℝ :=
  ‖∑ x ∈ S, character (k*x)‖ ^ 2

private def pairs (S : Finset (ZMod n)) (h : ZMod n) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, if x-y = h then 1 else 0

private theorem power_coe (S : Finset (ZMod n)) (k : ZMod n) :
    (power S k : ℂ) = ∑ x ∈ S, ∑ y ∈ S, character (k * (x-y)) := by
  rw [power, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, mul_sub, sub_eq_add_neg]

private theorem power_sum (S : Finset (ZMod n)) :
    ∑ k, power S k = (n : ℝ) * S.card := by
  let v : EuclideanSpace ℂ (ZMod n) := WithLp.toLp 2 fun x => if x ∈ S then 1 else 0
  have hv : ‖v‖^2 = (S.card : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [v, apply_ite, ite_pow]
  have ht (k) : ‖transform v k‖^2 = power S k := by
    simp [transform, v, power, ite_mul]
  simpa only [ht, hv] using parseval v

private theorem pairs_fourier (S : Finset (ZMod n)) (h : ZMod n) :
    (n : ℝ) * pairs S h =
      ∑ k, power S k * (character (k*(-h))).re := by
  have he : (∑ k, (power S k : ℂ) * character (k*(-h))) =
      ((n * pairs S h : ℝ) : ℂ) := by
    simp_rw [power_coe, sum_mul]
    rw [sum_comm, pairs, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm, Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp_rw [← AddChar.map_add_eq_mul, ← mul_add, ← sub_eq_add_neg, sum_character]
    by_cases hh : x-y = h <;> simp [sub_eq_zero, hh]
  simpa only [Complex.re_sum, Complex.re_ofReal_mul, Complex.ofReal_re] using
    congrArg Complex.re he.symm

private theorem pairs_average (S : Finset (ZMod n)) (h : ZMod n) :
    (n : ℝ) * (∑ u : (ZMod n)ˣ, pairs S (u.val*h)) =
      (n.totient : ℝ) * ∑ k, power S k * ρ (k*h) := by
  rw [mul_sum]
  simp_rw [pairs_fourier]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have he (u : (ZMod n)ˣ) : k * -(u.val*h) = u.val * -(k*h) := by ring
  have ht : (n.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos _)).ne'
  simp_rw [he]
  rw [← mul_sum, ← rho_neg (k*h), ρ, mul_left_comm, mul_div_cancel₀ _ ht]

private theorem power_twist (u : (ZMod n)ˣ) (T : Finset (ZMod n)) (h : ZMod n) :
    power (twist u T) (u.val*h) = power T h := by
  have he : ∑ k ∈ twist u T, character (u.val*h*k) = ∑ k ∈ T, character (h*k) := by
    refine sum_bij' (fun k _ => u.val*k) (fun k _ => (u⁻¹).val*k)
      (fun k hk => (mem_filter.mp hk).2) ?_ ?_ ?_ ?_
    · intro k hk
      simp [twist, ← mul_assoc, hk]
    · intro k _
      simp [← mul_assoc]
    · intro k _
      simp [← mul_assoc]
    · intro k _
      rw [mul_right_comm, mul_comm h]
  exact congrArg (fun z : ℂ => ‖z‖ ^ 2) he

private theorem moment_by_diff (u : (ZMod n)ˣ) (S T : Finset (ZMod n)) :
    (∑ x ∈ S, ∑ y ∈ S, ‖∑ k ∈ twist u T, character (k*(x-y))‖ ^ 2) =
      ∑ h, power T h * pairs S (u.val*h) := by
  simp_rw [pairs, mul_sum]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  let h := (u⁻¹).val * (x-y)
  have he : u.val*h = x-y := by simp [h, ← mul_assoc]
  have he' : ‖∑ k ∈ twist u T, character (k*(x-y))‖ ^ 2 = power (twist u T) (x-y) := by
    simp only [power, mul_comm _ (x-y)]
  rw [he', ← he, power_twist]
  simp

/-- At a nonzero difference, every primitive frequency has a nonzero
argument in the Ramanujan kernel. -/
private theorem primitive_loss (ho : Odd n) (S : Finset (ZMod n)) (h : ZMod n) (hh : h ≠ 0) :
    (7 / 8 : ℝ) * (∑ k : (ZMod n)ˣ, power S k.val) ≤
      (n : ℝ) * S.card - ∑ k, power S k * ρ (k*h) := by
  let f (k : ZMod n) := power S k * (1 - ρ (k*h))
  have hn (k) : 0 ≤ f k := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (rho_le_one _))
  calc
    _ ≤ ∑ k : (ZMod n)ˣ, f k.val := by
      rw [mul_sum]
      refine sum_le_sum fun k _ => ?_
      have hne : k.val * h ≠ 0 :=
        fun h' => hh (k.isUnit.mul_left_cancel (h'.trans (mul_zero _).symm))
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith only [rho_le_eighth ho hne]) (sq_nonneg _)
    _ ≤ ∑ k, f k := by
      rw [← sum_image (s := univ) (f := f) (Units.val_injective.injOn)]
      exact sum_le_univ_sum_of_nonneg hn
    _ = _ := by
      simp only [f, mul_sub, mul_one, sum_sub_distrib, power_sum]

private theorem pairs_upper (ho : Odd n) (S : Finset (ZMod n)) {a t : ℝ}
    (ha : (S.card : ℝ) = a*n)
    (ht : t*(n : ℝ)^2 ≤ 7/8 * ∑ k : (ZMod n)ˣ, power S k.val) (h : ZMod n) :
    (n : ℝ) * (∑ u : (ZMod n)ˣ, pairs S (u.val*h)) ≤
      (n.totient : ℝ) * ((n : ℝ)^2*(a-t) + (if h = 0 then t*n^2 else 0)) := by
  rw [pairs_average]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  by_cases hh : h = 0
  · simp only [hh, mul_zero, rho_zero, mul_one, power_sum, ha, ite_true]
    exact le_of_eq (by ring)
  rw [ite_eq_right hh, add_zero]
  have hl := ht.trans (primitive_loss ho S h hh)
  rw [ha] at hl
  linarith only [hl]

/-- An explicit lower bound on the primitive Fourier energy of `S`
reduces the averaged second moment, with no symmetry assumptions on the
two sets. -/
theorem primitive_energy (ho : Odd n) (S T : Finset (ZMod n)) (hst : S.card = T.card)
    {a t : ℝ} (ha : (S.card : ℝ) = a*n)
    (ht : t*(n : ℝ)^2 ≤ 7/8 * ∑ k : (ZMod n)ˣ, ‖∑ x ∈ S, character (k.val*x)‖ ^ 2) :
    (∑ u : (ZMod n)ˣ, ∑ x ∈ S, ∑ y ∈ S,
        ‖∑ k ∈ twist u T, character (k*(x-y))‖ ^ 2) ≤
      (n.totient : ℝ) * (n : ℝ)^3 * (a^2 - a*(1-a)*t) := by
  have hz : power T 0 = (T.card : ℝ)^2 := by simp [power]
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  apply le_of_mul_le_mul_left _ hn
  simp_rw [moment_by_diff]
  rw [sum_comm, mul_sum]
  calc
    _ ≤ ∑ h, (n.totient : ℝ) * (power T h * ((n : ℝ)^2*(a-t)) +
        (if h = 0 then power T h * (t*n^2) else 0)) := by
      refine sum_le_sum fun h _ => ?_
      rw [← mul_sum, mul_left_comm, ← mul_ite_zero, ← mul_add, mul_left_comm (n.totient : ℝ)]
      exact mul_le_mul_of_nonneg_left (pairs_upper ho S ha ht h) (sq_nonneg _)
    _ = _ := by
      rw [← mul_sum, sum_add_distrib, ← sum_mul, sum_ite_eq', ite_eq_left (mem_univ _),
        power_sum, hz, ← hst, ha]
      ring

private theorem sum_units_of_support {R : Type*} [AddCommMonoid R] (f : ZMod n → R)
    (hf : ∀ k, ¬ IsUnit k → f k = 0) :
    (∑ k : (ZMod n)ˣ, f k.val) = ∑ k, f k := by
  rw [← sum_image (s := univ) (f := f) (Units.val_injective.injOn)]
  refine sum_subset (subset_univ _) fun k _ hk => hf k fun hu => ?_
  exact hk (mem_image.mpr ⟨hu.unit, mem_univ _, hu.unit_spec⟩)

/-- Cauchy-Schwarz in the primitive modes. A real test vector of mean
square one, supported in the primitive frequencies, detects this much
energy in the Fourier transform of a set. -/
theorem primitive_capture (S : Finset (ZMod n)) (v : ZMod n → ℝ)
    (hv : ∀ k, ¬ IsUnit k → transform (fun i => (v i : ℂ)) k = 0)
    (hvar : ∑ i, (v i)^2 = (n : ℝ)) :
    (∑ i ∈ S, v i)^2 ≤ ∑ k : (ZMod n)ˣ, ‖∑ x ∈ S, character (k.val*x)‖ ^ 2 := by
  let V : EuclideanSpace ℂ (ZMod n) := WithLp.toLp 2 fun i => (v i : ℂ)
  let w (i : ZMod n) : ℂ := if i ∈ S then 1 else 0
  have hV (k) (hk : ¬ IsUnit k) : transform V k = 0 := hv k hk
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have hnorm : ‖V‖^2 = (n : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [V, WithLp.ofLp_toLp, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hvar
  have hsum : ∑ k : (ZMod n)ˣ, ‖transform V k.val‖^2 = (n : ℝ)^2 := by
    rw [sum_units_of_support (fun k => ‖transform V k‖^2) (fun k hk => by simp [hV k hk]),
      parseval, hnorm, sq]
  have hw (k) : ‖transform w (-k)‖ = ‖∑ x ∈ S, character (k*x)‖ := by
    have he : transform w (-k) = conj (∑ x ∈ S, character (k*x)) := by
      simp [w, transform, neg_mul, ite_mul, AddChar.map_neg_eq_conj]
    rw [he, RCLike.norm_conj]
  have he : (∑ k : (ZMod n)ˣ, transform V k.val * transform w (-k.val)) =
      (((n : ℝ) * (∑ i ∈ S, v i) : ℝ) : ℂ) := by
    rw [sum_units_of_support (fun k => transform V k * transform w (-k))
      (fun k hk => by simp [hV k hk]), transform_pairing]
    simp [V, w, mul_ite, Complex.ofReal_sum]
  apply le_of_mul_le_mul_left _ (pow_pos hn 2)
  calc
    _ = ‖∑ k : (ZMod n)ˣ, transform V k.val * transform w (-k.val)‖^2 := by
      rw [he, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    _ ≤ (∑ k : (ZMod n)ˣ, ‖transform V k.val‖ * ‖transform w (-k.val)‖)^2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      simpa only [norm_mul] using norm_sum_le (univ : Finset (ZMod n)ˣ)
        (fun k => transform V k.val * transform w (-k.val))
    _ ≤ _ := by
      simpa only [hsum, hw] using sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod n)ˣ)
        (fun k => ‖transform V k.val‖) (fun k => ‖transform w (-k.val)‖)

end A36.Moment
