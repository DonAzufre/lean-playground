module

public import LeanPlayground.A36.Character
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units

/-!
# Normalized Ramanujan sums on a cyclic group

Unit multiplication acts transitively on each set of elements of fixed
additive order. Summing the character over these sets gives the Möbius
function by inversion of the character sum over each subgroup.
-/

@[expose] public noncomputable section

namespace A36.Ramanujan

open Finset
open scoped ArithmeticFunction.Moebius

variable {n : ℕ} [NeZero n]

/-- Unit average of the real part of the primitive character. -/
def ρ (x : ZMod n) : ℝ :=
  (∑ k : (ZMod n)ˣ, (character (k.val * x)).re) / n.totient

theorem order_dvd (x : ZMod n) : addOrderOf x ∣ n := by
  simpa only [ZMod.card] using (addOrderOf_dvd_card (x := x))

omit [NeZero n] in
theorem order_mul_unit (u : (ZMod n)ˣ) (x : ZMod n) :
    addOrderOf (u.val * x) = addOrderOf x := by
  have h (k : ℕ) : addOrderOf (u.val * x) ∣ k ↔ addOrderOf x ∣ k := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, addOrderOf_dvd_iff_nsmul_eq_zero,
      nsmul_eq_mul, nsmul_eq_mul, mul_left_comm]
    exact ⟨fun h => u.isUnit.mul_left_cancel (by rw [h, mul_zero]), fun h => by rw [h, mul_zero]⟩
  exact Nat.dvd_antisymm ((h _).mpr dvd_rfl) ((h _).mp dvd_rfl)

/-- Each element is a unit multiple of the canonical element of its order. -/
theorem unit_repr (x : ZMod n) :
    ∃ u : (ZMod n)ˣ, x = u.val * ((n / addOrderOf x : ℕ) : ZMod n) := by
  obtain ⟨d, hd, u, hu, rfl⟩ := ZMod.eq_unit_mul_divisor x
  refine ⟨hu.unit, ?_⟩
  change u * ↑d = hu.unit.val * ((n / addOrderOf (hu.unit.val * ↑d) : ℕ) : ZMod n)
  rw [order_mul_unit, ZMod.addOrderOf_coe _ (NeZero.ne n), Nat.gcd_eq_right hd,
    Nat.div_div_self hd (NeZero.ne _), IsUnit.unit_spec]

theorem card_order {d : ℕ} (hd : d ∣ n) :
    #{x : ZMod n | addOrderOf x = d} = d.totient :=
  IsAddCyclic.card_addOrderOf_eq_totient (by rwa [ZMod.card])

private theorem subgroup_sum {d : ℕ} (hd : d ∣ n) :
    (∑ x : ZMod n with d • x = 0, character x) = if d = 1 then 1 else 0 := by
  by_cases h1 : d = 1
  · simp [h1, sum_filter]
  rw [ite_eq_right h1]
  have hp := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
  obtain ⟨a, ha⟩ := card_pos.mp ((Nat.totient_pos.mpr hp).trans_eq (card_order hd).symm)
  have he := (mem_filter.mp ha).2
  have ha0 : d • a = 0 := he ▸ addOrderOf_nsmul_eq_zero a
  have hne : character a ≠ 1 := by
    rw [Ne, character_eq_one_iff]
    rintro rfl
    exact h1 (by simpa using he.symm)
  have hsum : character a * (∑ x : ZMod n with d • x = 0, character x) =
      ∑ x : ZMod n with d • x = 0, character x := by
    rw [mul_sum]
    refine sum_bij' (fun x _ => a + x) (fun x _ => x - a) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at *
      rw [smul_add, ha0, hx, zero_add]
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at *
      rw [smul_sub, ha0, hx, sub_zero]
    · intro x _
      exact add_sub_cancel_left a x
    · intro x _
      exact add_sub_cancel _ _
    · intro x _
      rw [AddChar.map_add_eq_mul]
  exact (mul_eq_zero.mp (by rw [sub_mul, hsum, one_mul, sub_self] :
    (character a - 1) * (∑ x : ZMod n with d • x = 0, character x) = 0)).resolve_left
      (sub_ne_zero.mpr hne)

/-- The character sum over the elements of each fixed additive order. -/
theorem sum_character_order {d : ℕ} (hd : d ∣ n) :
    (∑ x : ZMod n with addOrderOf x = d, character x) = (μ d : ℂ) := by
  let f (e : ℕ) := ∑ x : ZMod n with addOrderOf x = e, character x
  let g (e : ℕ) : ℂ := if e = 1 then 1 else 0
  have hm (m : ℕ) (hm : 0 < m) (hd' : m ∈ {e | e ∣ n}) :
      ∑ e ∈ m.divisors, f e = g m := by
    unfold f g
    rw [sum_fiberwise_eq_sum_filter univ m.divisors addOrderOf (fun x : ZMod n => character x)]
    simp only [Nat.mem_divisors, hm.ne', ne_eq, not_false_eq_true, and_true,
      addOrderOf_dvd_iff_nsmul_eq_zero]
    exact subgroup_sum hd'
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on (f := f) (g := g)
    {e | e ∣ n} (fun _ _ h₁ h₂ => dvd_trans h₁ h₂)).mp hm d
    (Nat.pos_of_dvd_of_pos hd (NeZero.pos _)) hd
  rw [sum_eq_single_of_mem (d, 1) (Nat.mem_divisorsAntidiagonal.mpr
    ⟨mul_one d, (Nat.pos_of_dvd_of_pos hd (NeZero.pos n)).ne'⟩)] at hinv
  · simpa [g, f] using hinv.symm
  · rintro ⟨a,b⟩ hab hne
    have hb : b ≠ 1 := by
      rintro rfl
      have h := (Nat.mem_divisorsAntidiagonal.mp hab).1
      exact hne (by simpa using h)
    simp [g, hb]

private theorem sum_shift (u : (ZMod n)ˣ) (x : ZMod n) :
    (∑ k : (ZMod n)ˣ, character (k.val * (u.val * x))) =
      ∑ k : (ZMod n)ˣ, character (k.val * x) := by
  refine Fintype.sum_equiv (Equiv.mulRight u) _ _ fun k => ?_
  rw [← mul_assoc]
  rfl

private theorem sum_eq_of_order {x y : ZMod n} (h : addOrderOf x = addOrderOf y) :
    (∑ k : (ZMod n)ˣ, character (k.val * x)) =
      ∑ k : (ZMod n)ˣ, character (k.val * y) := by
  obtain ⟨u, hu⟩ := unit_repr x
  obtain ⟨v, hv⟩ := unit_repr y
  rw [h] at hu
  rw [hu, sum_shift]
  symm
  exact (congrArg (fun z => ∑ k : (ZMod n)ˣ, character (k.val * z)) hv).trans (sum_shift v _)

/-- Averaging over units or over elements of the same order gives the
same character average. -/
theorem sum_character_units_eq (x : ZMod n) :
    (∑ k : (ZMod n)ˣ, character (k.val * x)) =
      (n.totient : ℂ) * ((μ (addOrderOf x) : ℂ) / (addOrderOf x).totient) := by
  let D := univ.filter fun y : ZMod n => addOrderOf y = addOrderOf x
  have hD : #D = (addOrderOf x).totient := card_order (order_dvd x)
  have hf (k : (ZMod n)ˣ) :
      ∑ y ∈ D, character (k.val * y) = (μ (addOrderOf x) : ℂ) := by
    rw [← sum_character_order (order_dvd x)]
    refine sum_bij' (fun y _ => k.val * y) (fun y _ => k⁻¹.val * y)
      ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · exact fun y hy => mem_filter.mpr ⟨mem_univ _, (order_mul_unit k y).trans (mem_filter.mp hy).2⟩
    · exact fun y hy => mem_filter.mpr ⟨mem_univ _, (order_mul_unit k⁻¹ y).trans (mem_filter.mp hy).2⟩
    · intro y _
      rw [← mul_assoc, Units.inv_mul, one_mul]
    · intro y _
      rw [← mul_assoc, Units.mul_inv, one_mul]
  have hpos := Nat.totient_pos.mpr (addOrderOf_pos x)
  rw [← mul_div_assoc, eq_div_iff (Nat.cast_ne_zero.mpr hpos.ne'), mul_comm]
  calc
    _ = ∑ _y ∈ D, ∑ k : (ZMod n)ˣ, character (k.val * x) := by
      rw [sum_const, nsmul_eq_mul, hD]
    _ = ∑ y ∈ D, ∑ k : (ZMod n)ˣ, character (k.val * y) :=
      sum_congr rfl fun _ hy => sum_eq_of_order (mem_filter.mp hy).2.symm
    _ = _ := by
      rw [sum_comm]
      simp only [hf, sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]

/-- Hölder's formula, normalized by the number of units. -/
theorem rho_eq (x : ZMod n) :
    ρ x = (μ (addOrderOf x) : ℝ) / (addOrderOf x).totient := by
  have ht : (n.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos n)).ne'
  rw [ρ, ← Complex.re_sum, sum_character_units_eq]
  have hc : (n.totient : ℂ) * ((μ (addOrderOf x) : ℂ) / (addOrderOf x).totient) =
      ((n.totient * ((μ (addOrderOf x) : ℝ) / (addOrderOf x).totient) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hc, Complex.ofReal_re, mul_div_cancel_left₀ _ ht]

theorem sum_character_units (x : ZMod n) :
    (∑ k : (ZMod n)ˣ, character (k.val * x)) = (n.totient : ℂ) * ρ x := by
  rw [sum_character_units_eq, rho_eq]
  push_cast
  rfl

@[simp] theorem rho_zero : ρ (0 : ZMod n) = 1 := by
  simp [rho_eq]

@[simp] theorem rho_neg (x : ZMod n) : ρ (-x) = ρ x := by
  rw [rho_eq, rho_eq, addOrderOf_neg]

@[simp] theorem rho_mul_unit (u : (ZMod n)ˣ) (x : ZMod n) : ρ (u.val * x) = ρ x := by
  rw [rho_eq, rho_eq, order_mul_unit]

end A36.Ramanujan
