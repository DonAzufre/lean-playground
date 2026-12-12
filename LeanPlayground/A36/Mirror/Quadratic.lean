module

public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A quadratic character in a local reflection sum

An even multiplicative character on the prime field is the square of
another character. Grouping terms by their squares then yields two
Jacobi sums of norm equal to the square root of the field size.
-/

@[expose] public section

namespace A36.Mirror

open Finset
open scoped ComplexConjugate

variable {p : ℕ} [hp' : Fact p.Prime]

theorem norm_unit (χ : MulChar (ZMod p) ℂ) {x : ZMod p} (hx : x ≠ 0) : ‖χ x‖ = 1 := by
  exact Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity (Units.mk0 x hx))

private theorem square_root (hp : 11 ≤ p) (χ : MulChar (ZMod p) ℂ) (h : χ (-1) = 1) :
    ∃ κ : MulChar (ZMod p) ℂ, κ^2 = χ := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (χ g) zero_lt_two
  have hne : z ≠ 0 := fun h0 => ((MulChar.apply_ne_zero_iff (χ := χ)).mpr g.isUnit)
    (by rw [← hz, h0]; norm_num)
  have hm : Units.mk0 z hne ∈ rootsOfUnity (Fintype.card (ZMod p)ˣ) ℂ := by
    rw [mem_rootsOfUnity, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    have he : Even (Fintype.card (ZMod p)ˣ) := by
      rw [Fintype.card_units, ZMod.card]
      exact hp'.out.even_sub_one (by omega)
    obtain ⟨k,hk⟩ := he
    have hs : ((g : ZMod p) ^ k)^2 = 1 := by
      rw [← pow_mul, mul_two, ← hk, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
    rw [hk, ← two_mul, pow_mul, hz, ← map_pow]
    rcases sq_eq_one_iff.mp hs with h1|h1
    · rw [h1, map_one]
    · rw [h1, h]
  exact ⟨MulChar.ofRootOfUnity hm hg, (MulChar.eq_iff hg _ _).mpr (by
    rw [MulChar.pow_apply_coe, MulChar.ofRootOfUnity_spec, Units.val_mk0, hz])⟩

private theorem quadratic_fibers (hp : 11 ≤ p) (ψ : MulChar (ZMod p) ℂ) (hψ : ψ ≠ 1)
    (h₂ : ψ^2 = 1) (y : ZMod p) : (↑(#{x : ZMod p | x^2 = y}) : ℂ) = ψ y + 1 := by
  have hp₂ : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  let ε := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have he : ε ≠ 1 := (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := ℂ))).mpr
    (quadraticChar_ne_one hp₂)
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hneg (φ : MulChar (ZMod p) ℂ) (hφ : φ ≠ 1) (hs : φ^2 = 1) : φ g = -1 := by
    have ht : φ g ^ 2 = 1 := by
      rw [← MulChar.pow_apply_coe, hs, MulChar.one_apply_coe]
    exact (sq_eq_one_iff.mp ht).resolve_left fun h => hφ
      ((MulChar.eq_iff hg _ _).mpr (h.trans (MulChar.one_apply_coe _).symm))
  have hε : ε^2 = 1 := ((quadraticChar_isQuadratic _).comp _).sq_eq_one
  have hEq : ψ = ε := (MulChar.eq_iff hg _ _).mpr ((hneg _ hψ h₂).trans (hneg _ he hε).symm)
  rw [hEq]
  have hc := congrArg (Int.cast : ℤ → ℂ) (quadraticChar_card_sqrts hp₂ y)
  simpa [Set.toFinset_ofPred, ε, MulChar.ringHomComp_apply] using hc

private theorem jacobi_norm {χ ψ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1)
    (hψ : ψ ≠ 1) (hχψ : χ*ψ ≠ 1) : ‖jacobiSum χ ψ‖ = Real.sqrt p := by
  have hp : ringChar ℂ ≠ ringChar (ZMod p) := by
    rw [ZMod.ringChar_zmod_n, ringChar.eq_zero]
    exact (NeZero.ne p).symm
  have hc : conj (jacobiSum χ ψ) = jacobiSum χ⁻¹ ψ⁻¹ := by
    simp only [jacobiSum, map_sum, map_mul, ← Complex.star_def, MulChar.star_apply']
  apply (Real.sqrt_sq (norm_nonneg _)).symm.trans
  congr 1
  apply Complex.ofReal_injective
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hc,
    jacobiSum_mul_jacobiSum_inv hp hχ hψ hχψ, ZMod.card, Complex.ofReal_natCast]

private theorem sum_square (hp : 11 ≤ p) (ψ : MulChar (ZMod p) ℂ) (hψ : ψ ≠ 1)
    (h₂ : ψ^2 = 1) (κ : MulChar (ZMod p) ℂ) :
    (∑ x : ZMod p, (κ^2) x * ψ (1-x^2)) = jacobiSum (κ*ψ) ψ + jacobiSum κ ψ := by
  have hmap : ∀ i ∈ (univ : Finset (ZMod p)), i^2 ∈ (univ : Finset (ZMod p)) :=
    fun i _ => mem_univ _
  calc
    _ = ∑ x : ZMod p, κ (x^2) * ψ (1-x^2) := by
      simp only [MulChar.pow_apply' _ (by decide : 2 ≠ 0), map_pow]
    _ = ∑ y, ∑ _x ∈ univ.filter (fun x : ZMod p => x^2 = y), κ y * ψ (1-y) :=
      (sum_fiberwise_of_maps_to' (g := fun x : ZMod p => x^2) hmap (fun y => κ y * ψ (1-y))).symm
    _ = _ := by
      rw [jacobiSum, jacobiSum, ← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_const, nsmul_eq_mul, quadratic_fibers hp ψ hψ h₂, MulChar.mul_apply]
      ring

/-- A character sum with one nontrivial quadratic character. -/
theorem quadratic_bound (hp : 11 ≤ p) (χ ψ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1)
    (hψ : ψ ≠ 1) (h₂ : ψ^2 = 1) :
    ‖∑ x : ZMod p, χ x * ψ ((x+1)/(x-1))‖ ≤ 2 * Real.sqrt p := by
  have hs : (∑ x : ZMod p, χ x * ψ ((x+1)/(x-1))) =
      ψ (-1) * ∑ x : ZMod p, χ x * ψ (1-x^2) := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have hu := (MulChar.isQuadratic_iff_sq_eq_one.mpr h₂).inv
    rw [div_eq_mul_inv, map_mul, ← MulChar.inv_apply', hu, ← map_mul, mul_left_comm (ψ (-1)),
      ← map_mul, show (x+1)*(x-1) = -1*(1-x^2) by ring]
  rw [hs, norm_mul, norm_unit ψ (neg_ne_zero.mpr one_ne_zero), one_mul]
  by_cases h : χ (-1) = 1
  · obtain ⟨κ,rfl⟩ := square_root hp χ h
    have hκ : κ ≠ 1 := by intro he; simp [he] at hχ
    have hκψ : κ * ψ ≠ 1 := by
      intro he
      have ht := congrArg (fun a : MulChar (ZMod p) ℂ => a^2) he
      simp [mul_pow, h₂] at ht
      exact hχ ht
    have hκψψ : κ * ψ * ψ ≠ 1 := by rwa [mul_assoc, ← sq, h₂, mul_one]
    rw [sum_square hp ψ hψ h₂ κ]
    exact (norm_add_le _ _).trans (by
      rw [jacobi_norm hκψ hψ hκψψ, jacobi_norm hκ hψ hκψ, two_mul])
  · have hz : (∑ x : ZMod p, χ x * ψ (1-x^2)) = 0 := by
      apply (mul_left_cancel₀ (sub_ne_zero.mpr h))
      rw [mul_zero, sub_mul, one_mul, sub_eq_zero, mul_sum]
      refine Fintype.sum_equiv (Equiv.neg _) _ _ fun x => ?_
      rw [Equiv.neg_apply, neg_sq, ← mul_assoc, ← map_mul, neg_one_mul]
    rw [hz, norm_zero]
    exact mul_nonneg zero_le_two (Real.sqrt_nonneg _)

end A36.Mirror
