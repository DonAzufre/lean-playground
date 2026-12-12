module

public import LeanPlayground.A36.Cycle65.QRSign
public import LeanPlayground.A36.ThreePrime.Rows
public import Mathlib.Algebra.Field.ZMod

/-! # Transforming the quadratic character modulo thirteen -/

@[expose] public section

namespace A36.Cycle65

open Finset ThreePrime IsLocalRing

variable {K : Type*} [Field K] {u : K}

private theorem exp_mod (hu : IsPrimitiveRoot u 13) (k : ℕ) : u ^ (k % 13) = u ^ k := by
  rw [hu.eq_orderOf, pow_mod_orderOf]

noncomputable def gauss (u : K) := ∑ i : ZMod 13, (qrSign i : K) * u ^ i.val

theorem qr_dft (hu : IsPrimitiveRoot u 13) (j : ZMod 13) :
    ∑ i : ZMod 13, (qrSign i : K) * u ^ (i.val * j.val) = gauss u * (qrSign j : K) := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  by_cases hj : j = 0
  · subst j
    simp only [ZMod.val_zero, mul_zero, pow_zero, mul_one, ← Int.cast_sum, qrSign_sum,
      show qrSign 0 = 0 by decide, Int.cast_zero]
  rw [gauss, sum_mul]
  refine Fintype.sum_equiv (Equiv.mulRight₀ j hj) _ _ fun i => ?_
  change _ = (qrSign (i*j) : K) * u ^ (i*j).val * (qrSign j : K)
  have hs : (qrSign j : K)^2 = 1 := by rw [← Int.cast_pow, qrSign_sq j hj, Int.cast_one]
  have he : u ^ (i*j).val = u ^ (i.val*j.val) := by
    rw [ZMod.val_mul, exp_mod hu]
  rw [he, qrSign_mul, Int.cast_mul, mul_right_comm (qrSign i : K) _ (u ^ _),
    mul_assoc _ (qrSign j : K) (qrSign j : K), ← sq, hs, mul_one]

theorem gauss_ne [CharZero K] (hu : IsPrimitiveRoot u 13) : gauss u ≠ 0 := by
  intro h
  have hz : ∑ i : ZMod 13, u ^ (i.val * (-(1 : ZMod 13)).val) *
      (∑ j : ZMod 13, (qrSign j : K) * u ^ (i.val*j.val)) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    simp_rw [Nat.mul_comm i.val (ZMod.val _), qr_dft hu, h, zero_mul, mul_zero]
  simp_rw [Finset.mul_sum, mul_left_comm (u ^ _) (qrSign _ : K)] at hz
  rw [sum_comm] at hz
  simp_rw [← Finset.mul_sum, orthogonal hu] at hz
  simp [mul_ite, show qrSign 1 = 1 by decide] at hz

theorem conv_gauss (hu : IsPrimitiveRoot u 13) (Y : ZMod 13 → K) (i : ZMod 13) :
    ∑ j : ZMod 13, (qrSign (i-j) : K) * (∑ k : ZMod 13, Y k * u ^ (j.val*k.val)) =
      gauss u * ∑ k : ZMod 13, (qrSign k : K) * Y k * u ^ (i.val*k.val) := by
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have hqr := qr_dft hu k
  have hneg (j : ZMod 13) : qrSign (i - (j+i)) = qrSign j := by
    rw [show i - (j+i) = -j by abel]
    exact (by decide +kernel : ∀ j : ZMod 13, qrSign (-j) = qrSign j) j
  rw [← mul_assoc (gauss _) _ (u ^ _), ← mul_assoc (gauss _) _ (Y k), ← hqr, sum_mul, sum_mul]
  refine Fintype.sum_equiv (Equiv.addRight i).symm _ _ ?_
  intro j
  obtain ⟨l, rfl⟩ := (Equiv.addRight i).surjective j
  rw [Equiv.symm_apply_apply, Equiv.coe_addRight, hneg]
  have he : u ^ ((l + i).val * k.val) = u ^ (l.val*k.val) * u ^ (i.val*k.val) := by
    rw [ZMod.val_add, pow_mul, exp_mod hu, ← pow_mul, add_mul, pow_add]
  rw [he]
  ring

theorem gauss_reduce (V : ValuationSubring K) [CharP (ResidueField V) 13]
    (hu : IsPrimitiveRoot u 13) :
    ∃ t : V, (t : K) = gauss u ∧ residue V t = 0 := by
  let U : V := ⟨u, root_mem V (by decide) hu.pow_eq_one⟩
  have hU : residue V U = 1 := by
    have h : (residue V U - 1)^13 = 0 := by
      let : Fact (Nat.Prime 13) := ⟨by decide⟩
      rw [sub_pow_char, ← map_pow, one_pow, sub_eq_zero]
      have hp : U ^ 13 = 1 := V.subtype_injective (by rw [map_pow, map_one]; exact hu.pow_eq_one)
      rw [hp, map_one]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)
  refine ⟨∑ i : ZMod 13, (qrSign i : V) * U ^ i.val, ?_, ?_⟩
  · change V.subtype (∑ i : ZMod 13, (qrSign i : V) * U ^ i.val) = _
    simp only [map_sum, map_mul, map_intCast, map_pow]
    rfl
  · simp only [map_sum, map_mul, map_intCast, map_pow, hU, one_pow, mul_one, ← Int.cast_sum,
      qrSign_sum, Int.cast_zero]

end A36.Cycle65
