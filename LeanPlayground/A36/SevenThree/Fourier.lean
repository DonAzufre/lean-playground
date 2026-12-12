module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Characters and inversion on the seven-point cycle -/

@[expose] public section

namespace A36.SevenThree

open Finset
open scoped Classical

variable {K : Type*} [Field K] {w : K}

private theorem exp_mod (hw : IsPrimitiveRoot w 7) (k : ℕ) :
    w ^ (k % 7) = w ^ k := by rw [hw.eq_orderOf, pow_mod_orderOf]

noncomputable def chi (hw : IsPrimitiveRoot w 7) : AddChar (ZMod 7) K where
  toFun i := w ^ i.val
  map_zero_eq_one' := by simp
  map_add_eq_mul' i j := by rw [ZMod.val_add, ← pow_add, exp_mod hw]

theorem chi_mul (hw : IsPrimitiveRoot w 7) (i j : ZMod 7) :
    chi hw (i * j) = w ^ (i.val * j.val) := by
  change w ^ (i * j).val = _
  rw [ZMod.val_mul, exp_mod hw]

theorem ortho (hw : IsPrimitiveRoot w 7) (j : ZMod 7) :
    ∑ l, chi hw (l * j) = if j = 0 then (7 : K) else 0 := by
  by_cases hj : j = 0
  · simp [hj, ZMod.card]
  rw [ite_eq_right hj]
  simp_rw [mul_comm _ j]
  change (∑ x, ((chi hw).mulShift j) x) = 0
  rw [AddChar.sum_eq_ite ((chi hw).mulShift j)]
  apply ite_eq_right
  refine AddChar.ne_zero_iff.mpr ⟨1, ?_⟩
  rw [AddChar.mulShift_apply, mul_one]
  change w ^ j.val ≠ 1
  rwa [Ne, hw.pow_eq_one_iff_dvd, Nat.dvd_iff_mod_eq_zero,
    Nat.mod_eq_of_lt j.val_lt, ZMod.val_eq_zero]

/-- Fourier inversion without dividing by the length. -/
theorem inv7 (hw : IsPrimitiveRoot w 7) (x : ZMod 7 → K) (s : ZMod 7) :
    (∑ l : ZMod 7, (∑ r, x r * w ^ (l.val * r.val)) * w ^ (l.val * (-s).val)) = x s * 7 := by
  simp_rw [← chi_mul hw, sum_mul, mul_assoc, ← AddChar.map_add_eq_mul, ← mul_add]
  rw [sum_comm]
  simp_rw [← mul_sum, ortho hw]
  simp [← sub_eq_add_neg, sub_eq_zero, mul_ite]

theorem chi_mul_inj (hw : IsPrimitiveRoot w 7) (d : ZMod 7) (hd : d ≠ 0) :
    Function.Injective (fun j => chi hw (d * j)) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro i j h
  exact mul_left_cancel₀ hd (ZMod.val_injective 7 (hw.pow_inj (d * i).val_lt (d * j).val_lt h))

end A36.SevenThree
