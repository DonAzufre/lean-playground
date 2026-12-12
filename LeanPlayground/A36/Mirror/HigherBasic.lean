module

public import LeanPlayground.A36.Flags.Trace
public import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.Units

/-!
# Multiplicative characters at a prime power

For a nonzero frequency that is a unit the multiplicative Gauss sum
has squared absolute value at most the modulus. At a prime power of
exponent at least two, a character trivial on the last principal
units has transform supported on nonunits, and conversely.
-/

@[expose] public noncomputable section

namespace A36.Mirror

open Finset ThreePrime

section General

variable {n : ℕ} [NeZero n]

theorem mulChar_unit_norm (ψ : MulChar (ZMod n) ℂ) {x : ZMod n} (hx : IsUnit x) :
    ‖ψ x‖ = 1 := by
  have h : ψ x ^ Fintype.card (ZMod n)ˣ = 1 := by
    rw [← hx.unit_spec, ← MulChar.pow_apply_coe, ψ.pow_card_eq_one, MulChar.one_apply_coe]
  exact (pow_left_inj₀ (norm_nonneg _) (zero_le_one' ℝ)
    (Fintype.card_pos (α := (ZMod n)ˣ)).ne').mp (by rw [← norm_pow, h, norm_one, one_pow])

theorem transform_scale_unit (ψ : MulChar (ZMod n) ℂ) (x : ZMod n) {u : ZMod n}
    (hu : IsUnit u) : ψ u * transform ψ (x*u) = transform ψ x := by
  simp only [transform, mul_sum]
  refine Fintype.sum_equiv hu.unit.mulLeft _ _ fun y => ?_
  rw [Units.mulLeft_apply, hu.unit_spec, map_mul ψ, mul_assoc x, mul_assoc]

theorem transform_unit_bound (ψ : MulChar (ZMod n) ℂ) {x : ZMod n} (hx : IsUnit x) :
    ‖transform ψ x‖ ^ 2 ≤ (n : ℝ) := by
  have hp : 0 < ∑ y, ‖ψ y‖ ^ 2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨1, mem_univ _, by simp⟩
  apply le_of_mul_le_mul_right _ hp
  have hpv := Flags.parseval (WithLp.toLp 2 (fun y => ψ y))
  rw [EuclideanSpace.norm_sq_eq] at hpv
  change ∑ y, ‖transform ψ y‖ ^ 2 = (n : ℝ) * ∑ y, ‖ψ y‖ ^ 2 at hpv
  rw [← hpv, mul_sum, ← Equiv.sum_comp hx.unit.mulLeft (fun y => ‖transform ψ y‖ ^ 2)]
  refine sum_le_sum fun y _ => ?_
  rw [Units.mulLeft_apply, hx.unit_spec]
  by_cases hy : IsUnit y
  · have h := congrArg norm (transform_scale_unit ψ x hy)
    rw [norm_mul, mulChar_unit_norm ψ hy, one_mul] at h
    rw [h, mulChar_unit_norm ψ hy, one_pow, mul_one]
  · rw [MulChar.map_nonunit ψ hy, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact sq_nonneg _

end General

variable {p d : ℕ} [Fact p.Prime] [NeZero (p*d)]

/-- Reduction to the prime field. -/
def residue : ZMod (p*d) →+* ZMod p := ZMod.castHom (dvd_mul_right p d) _

theorem unit_iff_residue (hd : ∃ k : ℕ, d = p ^ (k+1)) (x : ZMod (p*d)) :
    IsUnit x ↔ residue x ≠ 0 := by
  have hn : ∃ k : ℕ, p*d = p^(k+1) := by
    obtain ⟨k,rfl⟩ := hd
    exact ⟨k+1, (pow_succ' p (k+1)).symm⟩
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.isUnit_iff_coprime,
    Ne, ZMod.natCast_eq_zero_iff]
  obtain ⟨k,hk⟩ := hn
  have ha (t : ℕ) : t.Coprime (p*d) ↔ ¬p ∣ t := by
    rw [hk, Nat.coprime_pow_right_iff (Nat.succ_pos _), Nat.coprime_comm,
      Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)]
  exact ha _

theorem plus_minus_unit (hd : ∃ k : ℕ, d = p ^ (k+1)) {x y : ZMod (p*d)}
    (hx : IsUnit x) (hy : ¬ IsUnit y) : IsUnit (x+y) ∧ IsUnit (x-y) := by
  have h := not_ne_iff.mp (mt (unit_iff_residue hd y).mpr hy)
  simp only [unit_iff_residue hd, map_add, map_sub, h, add_zero, sub_zero]
  exact ⟨(unit_iff_residue hd x).mp hx, (unit_iff_residue hd x).mp hx⟩

omit [Fact p.Prime] in
theorem last_mul_eq_zero (x : ZMod (p*d)) :
    (d : ZMod (p*d))*x = 0 ↔ residue x = 0 := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, mul_comm (d : ZMod (p*d)), ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff]
  have hd : 0 < d := Nat.pos_of_mul_pos_left (NeZero.pos (p*d))
  exact ⟨Nat.dvd_of_mul_dvd_mul_right hd, fun h => Nat.mul_dvd_mul_right h d⟩

theorem nonunit_fix (hd : ∃ k : ℕ, d = p ^ (k+1)) {x : ZMod (p*d)}
    (hx : ¬ IsUnit x) : (1+d)*x = x := by
  have h := not_ne_iff.mp (mt (unit_iff_residue hd x).mpr hx)
  rw [add_mul, one_mul, (last_mul_eq_zero x).mpr h, add_zero]

omit [Fact p.Prime] in
theorem residue_last (hd : ∃ k : ℕ, d = p ^ (k+1)) :
    residue (d : ZMod (p*d)) = 0 := by
  rw [map_natCast, ZMod.natCast_eq_zero_iff]
  obtain ⟨k,rfl⟩ := hd
  exact dvd_pow_self _ (Nat.succ_ne_zero _)

omit [Fact p.Prime] in
theorem last_sq_zero (hd : ∃ k : ℕ, d = p ^ (k+1)) :
    (d : ZMod (p*d))^2 = 0 := by
  rw [sq, last_mul_eq_zero, residue_last hd]

theorem last_unit (hd : ∃ k : ℕ, d = p ^ (k+1)) (x : ZMod (p*d)) :
    IsUnit (1 + d*x) := by
  rw [unit_iff_residue hd, map_add, map_one, map_mul, residue_last hd, zero_mul, add_zero]
  exact one_ne_zero

omit [Fact p.Prime] in
theorem last_pow (hd : ∃ k : ℕ, d = p ^ (k+1)) (a : ℕ) :
    (1 + d : ZMod (p*d))^a = 1 + d * a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    linear_combination (a : ZMod (p*d)) * last_sq_zero hd

omit [Fact p.Prime] in
theorem last_apply (hd : ∃ k : ℕ, d = p ^ (k+1))
    (ψ : MulChar (ZMod (p*d)) ℂ) (x : ZMod (p*d)) :
    ψ (1 + d*x) = ψ (1+d) ^ x.val := by
  rw [← map_pow, last_pow hd, ZMod.natCast_zmod_val]

theorem last_injective (hd : ∃ k : ℕ, d = p ^ (k+1))
    (ψ : MulChar (ZMod (p*d)) ℂ) (hψ : ψ (1+d) ≠ 1) (x : ZMod (p*d))
    (hx : ψ (1 + d*x) = 1) : residue x = 0 := by
  have hp : orderOf (ψ (1+d)) ∣ p := by
    rw [orderOf_dvd_iff_pow_eq_one, ← map_pow, last_pow hd, mul_comm (d : ZMod (p*d)),
      ← Nat.cast_mul, ZMod.natCast_self, add_zero, map_one]
  have ho := ((Nat.dvd_prime (Fact.out : p.Prime)).mp hp).resolve_left
    (mt orderOf_eq_one_iff.mp hψ)
  rw [last_apply hd, ← orderOf_dvd_iff_pow_eq_one, ho] at hx
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
  exact hx

theorem transform_nonunit_zero (hd : ∃ k : ℕ, d = p ^ (k+1))
    (ψ : MulChar (ZMod (p*d)) ℂ) (hψ : ψ (1+d) ≠ 1) {x : ZMod (p*d)} (hx : ¬ IsUnit x) :
    transform ψ x = 0 := by
  have hu : IsUnit (1+d : ZMod (p*d)) := by simpa using last_unit hd 1
  have h := transform_scale_unit ψ x hu
  rw [mul_comm x, nonunit_fix hd hx] at h
  exact (mul_eq_zero.mp (show (ψ (1+d) - 1) * transform ψ x = 0 by
    rw [sub_mul, one_mul, h, sub_self])).resolve_left (sub_ne_zero.mpr hψ)

theorem transform_unit_zero (hd : ∃ k : ℕ, d = p ^ (k+1))
    (ψ : MulChar (ZMod (p*d)) ℂ) (hψ : ψ (1+d) = 1) {x : ZMod (p*d)} (hx : IsUnit x) :
    transform ψ x = 0 := by
  have hz (z : ZMod (p*d)) : ψ (z+d) = ψ z := by
    by_cases hu : IsUnit z
    · rw [show z+d = z*(1+d*z⁻¹) by
        rw [mul_add, mul_one, mul_left_comm z, ZMod.mul_inv_of_unit z hu, mul_one],
        map_mul, last_apply hd, hψ, one_pow, mul_one]
    · have hzu : ¬ IsUnit (z+d) := by
        rw [unit_iff_residue hd, map_add, residue_last hd, add_zero]
        exact mt (unit_iff_residue hd z).mpr hu
      rw [ψ.map_nonunit hzu, ψ.map_nonunit hu]
  have h : character (x*(d : ZMod (p*d))) * transform ψ x = transform ψ x := by
    simp only [transform, mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight (d : ZMod (p*d))) _ _ fun z => ?_
    change _ = ψ (z + (d : ZMod (p*d))) * character (x * (z + (d : ZMod (p*d))))
    rw [hz, mul_add, AddChar.map_add_eq_mul]
    ring
  have hne : character (x*(d : ZMod (p*d))) ≠ 1 := by
    rw [Ne, character_eq_one_iff, mul_comm x, last_mul_eq_zero]
    exact (unit_iff_residue hd x).mp hx
  exact (mul_eq_zero.mp (show (character (x*(d : ZMod (p*d))) - 1) * transform ψ x = 0 by
    rw [sub_mul, one_mul, h, sub_self])).resolve_left (sub_ne_zero.mpr hne)

end A36.Mirror
