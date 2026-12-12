module

public import LeanPlayground.A36.Mirror.HigherBasic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Stationary residue classes at a prime power

Translate the first unit by multiplication by the last principal
unit. Each residue class of the sum is then multiplied by a scalar.
Only two classes can have scalar one.
-/

@[expose] public noncomputable section

namespace A36.Mirror

open Finset ThreePrime

theorem unit_card (n : ℕ) [NeZero n] :
    #{x : ZMod n | IsUnit x} = n.totient := by
  classical
  have h := Fintype.card_congr (ZMod.unitsEquivCoprime (n := n))
  rw [ZMod.card_units_eq_totient, Fintype.card_subtype] at h
  rw [h]
  congr 1
  exact filter_congr fun x _ => by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]

variable {p d : ℕ} [Fact p.Prime] [NeZero (p*d)]

theorem residue_card (r : ZMod p) : #{x : ZMod (p*d) | residue x = r} = d := by
  have h (q : ZMod p) : #{x : ZMod (p*d) | residue x = q} =
      #{x : ZMod (p*d) | residue x = r} := by
    let a : ZMod (p*d) := ↑(r-q).val
    have ha : residue a = r-q := by simp only [a, map_natCast, ZMod.natCast_zmod_val]
    apply card_bij' (fun x _ => x+a) (fun y _ => y-a)
    · intro x hx
      simp only [mem_filter, mem_univ, map_add, (mem_filter.mp hx).2, ha, true_and]
      abel
    · intro x hx
      simp only [mem_filter, mem_univ, map_sub, (mem_filter.mp hx).2, ha, true_and]
      abel
    · exact fun _ _ => add_sub_cancel_right _ _
    · exact fun _ _ => sub_add_cancel _ _
  have hc := sum_fiberwise (univ : Finset (ZMod (p*d))) residue (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one, card_univ, ZMod.card] at hc
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos p) <| calc
    _ = ∑ _q : ZMod p, #{x : ZMod (p*d) | residue x = r} := by simp [ZMod.card]
    _ = _ := (sum_congr rfl fun q _ => (h q).symm).trans hc

theorem transform_unit_product {n : ℕ} [NeZero n] (ψ : MulChar (ZMod n) ℂ)
    {x y : ZMod n} (hx : IsUnit x) (hy : IsUnit y) :
    ‖transform ψ x‖ * ‖transform (ψ⁻¹ : MulChar _ ℂ) y‖ ≤ (n : ℝ) := by
  nlinarith only [transform_unit_bound ψ hx, transform_unit_bound ψ⁻¹ hy,
    sq_nonneg (‖transform ψ x‖ - ‖transform (ψ⁻¹ : MulChar _ ℂ) y‖)]

private def scalar (d : ℕ) [NeZero (p*d)] (r : ZMod p) : ZMod (p*d) :=
  1 + d * (r.val : ZMod (p*d))

private theorem scalar_unit (hd : ∃ k : ℕ, d = p ^ (k+1)) (r : ZMod p) :
    IsUnit (scalar d r) := last_unit hd _

private theorem scalar_mul (hd : ∃ k : ℕ, d = p ^ (k+1)) (r s : ZMod p) :
    scalar d r * scalar d s = scalar d (r+s) := by
  have h : (d : ZMod (p*d))*((r.val : ZMod (p*d)) + s.val - (r+s).val) = 0 := by
    rw [last_mul_eq_zero]
    simp only [map_sub, map_add, map_natCast, ZMod.natCast_zmod_val, sub_self]
  unfold scalar
  linear_combination h + (r.val : ZMod (p*d)) * s.val * last_sq_zero hd

private theorem scalar_inj (hd : ∃ k : ℕ, d = p ^ (k+1))
    (ψ : MulChar (ZMod (p*d)) ℂ) (hψ : ψ (1+d) ≠ 1) {r s : ZMod p}
    (he : ψ (scalar d r) = ψ (scalar d s)) : r = s := by
  have h : ψ (scalar d (r-s)) = 1 := by
    apply mul_right_cancel₀ (MulChar.apply_ne_zero_iff.mpr (scalar_unit hd s) :
      ψ (scalar d s) ≠ 0)
    rw [← map_mul, scalar_mul hd, sub_add_cancel, he, one_mul]
  have := last_injective hd ψ hψ ((r-s).val : ZMod (p*d)) h
  rwa [map_natCast, ZMod.natCast_zmod_val, sub_eq_zero] at this

private theorem scalar_shift {x z : ZMod (p*d)} (hz : residue z ≠ 0) :
    z * scalar d (residue x / residue z) = z + (d : ZMod (p*d))*x := by
  have h : (d : ZMod (p*d)) *
      (z * ↑(residue x / residue z).val - x) = 0 := by
    rw [last_mul_eq_zero, map_sub, map_mul, map_natCast, ZMod.natCast_zmod_val,
      mul_div_cancel₀ _ hz, sub_self]
  unfold scalar
  linear_combination h

private def term (χ ψ : MulChar (ZMod (p*d)) ℂ) (x y : ZMod (p*d)) : ℂ :=
  χ x * χ⁻¹ y * transform ψ (x+y) * transform (ψ⁻¹ : MulChar _ ℂ) (x-y)

private def part (χ ψ : MulChar (ZMod (p*d)) ℂ) (y : ZMod (p*d)) (r : ZMod p) : ℂ :=
  ∑ x : ZMod (p*d) with residue x = r, term χ ψ x y

private theorem part_regular (hd : ∃ k : ℕ, d = p ^ (k+1))
    (χ ψ : MulChar (ZMod (p*d)) ℂ) (hψ : ψ (1+d) ≠ 1) (y : ZMod (p*d))
    (r : ZMod p) (hr : part χ ψ y r ≠ 0) :
    r ≠ 0 ∧ r + residue y ≠ 0 ∧ r - residue y ≠ 0 := by
  obtain ⟨x,hx,h⟩ := exists_ne_zero_of_sum_ne_zero hr
  have he := (mem_filter.mp hx).2
  have h₁ : IsUnit x := by
    by_contra hn
    simp [term, χ.map_nonunit hn] at h
  have h₂ : IsUnit (x+y) := by
    by_contra hn
    simp [term, transform_nonunit_zero hd ψ hψ hn] at h
  have h₃ : IsUnit (x-y) := by
    by_contra hn
    have hψ' : ψ⁻¹ (1+d) ≠ 1 := by rwa [MulChar.inv_apply_eq_inv', Ne, inv_eq_one]
    simp [term, transform_nonunit_zero hd ψ⁻¹ hψ' hn] at h
  simpa only [unit_iff_residue hd, map_add, map_sub, he] using And.intro h₁ (And.intro h₂ h₃)

private theorem scalar_sub (hd : ∃ k : ℕ, d = p ^ (k+1))
    (ψ : MulChar (ZMod (p*d)) ℂ) (r s : ZMod p) :
    ψ (scalar d (r-s)) = ψ (scalar d r) * ψ⁻¹ (scalar d s) := by
  rw [MulChar.inv_apply_eq_inv', ← div_eq_mul_inv,
    eq_div_iff (MulChar.apply_ne_zero_iff.mpr (scalar_unit hd s)),
    ← map_mul, scalar_mul hd, sub_add_cancel]

private theorem part_phase (hd : ∃ k : ℕ, d = p ^ (k+1))
    (χ ψ : MulChar (ZMod (p*d)) ℂ) (hψ : ψ (1+d) ≠ 1) (y : ZMod (p*d))
    (r : ZMod p) (hr : part χ ψ y r ≠ 0) :
    χ (1+d) = ψ (scalar d (r/(r+residue y) - r/(r-residue y))) := by
  obtain ⟨_,h₁,h₂⟩ := part_regular hd χ ψ hψ y r hr
  have hu : IsUnit (1+d : ZMod (p*d)) := by simpa using last_unit hd 1
  apply mul_right_cancel₀ hr
  rw [scalar_sub hd]
  unfold part
  simp only [sum_filter, mul_sum]
  refine Fintype.sum_equiv hu.unit.mulLeft _ _ fun x => ?_
  rw [Units.mulLeft_apply, hu.unit_spec]
  have hh : residue ((1+d : ZMod (p*d))*x) = residue x := by
    rw [map_mul, map_add, map_one, residue_last hd, add_zero, one_mul]
  rw [hh]
  by_cases hx : residue x = r
  · rw [ite_eq_left hx, ite_eq_left hx]
    have hp : (1+d : ZMod (p*d))*x+y = (x+y)*scalar d (r/(r+residue y)) := by
      have hp := scalar_shift (x := x) (z := x+y) (by rwa [map_add, hx])
      rw [map_add, hx] at hp
      rw [hp]
      ring
    have hm : (1+d : ZMod (p*d))*x-y = (x-y)*scalar d (r/(r-residue y)) := by
      have hm := scalar_shift (x := x) (z := x-y) (by rwa [map_sub, hx])
      rw [map_sub, hx] at hm
      rw [hm]
      ring
    unfold term
    rw [hp, hm, map_mul χ]
    rw [← transform_scale_unit ψ (x+y) (scalar_unit hd (r/(r+residue y))),
      ← transform_scale_unit (ψ⁻¹) (x-y) (scalar_unit hd (r/(r-residue y)))]
    ring
  · rw [ite_eq_right hx, ite_eq_right hx,mul_zero,mul_zero]

private theorem part_count (ho : Odd p) (hd : ∃ k : ℕ, d = p ^ (k+1))
    (χ ψ : MulChar (ZMod (p*d)) ℂ) (hψ : ψ (1+d) ≠ 1)
    (y : ZMod (p*d)) (hy : IsUnit y) :
    #{r : ZMod p | part χ ψ y r ≠ 0} ≤ 2 := by
  by_cases he : ∃ r, part χ ψ y r ≠ 0
  · obtain ⟨r,hr⟩ := he
    obtain ⟨hr₀,hr₁,hr₂⟩ := part_regular hd χ ψ hψ y r hr
    let s := residue y
    have hs : s ≠ 0 := (unit_iff_residue hd _).mp hy
    have htwo : (2 : ZMod p) ≠ 0 := by
      have hp := (Fact.out : p.Prime)
      have h : ¬ p ∣ 2 := by
        intro ht
        have := Nat.le_of_dvd (by decide : 0 < 2) ht
        exact (by decide : ¬Odd 2) ((le_antisymm this hp.two_le) ▸ ho)
      simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).mp h)
    refine (card_le_card (t := {r,-s^2/r}) ?_).trans (card_insert_le .. |>.trans (by simp))
    intro t ht
    have ht' := (mem_filter.mp ht).2
    obtain ⟨_,ht₁,ht₂⟩ := part_regular hd χ ψ hψ y t ht'
    have he' := scalar_inj hd ψ hψ
      ((part_phase hd χ ψ hψ y r hr).symm.trans (part_phase hd χ ψ hψ y t ht'))
    change r/(r+s) - r/(r-s) = t/(t+s) - t/(t-s) at he'
    change r+s ≠ 0 at hr₁
    change r-s ≠ 0 at hr₂
    change t+s ≠ 0 at ht₁
    change t-s ≠ 0 at ht₂
    have hmul : (2 : ZMod p)*s*((t-r)*(t*r+s^2)) = 0 := by
      field_simp at he'
      linear_combination -he'
    have hv := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero htwo hs)
    rw [mem_insert, mem_singleton, eq_div_iff hr₀]
    exact (mul_eq_zero.mp hv).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  · push Not at he
    simp [he]

private theorem term_bound (hd : ∃ k : ℕ, d = p ^ (k+1))
    (χ ψ : MulChar (ZMod (p*d)) ℂ) (hψ : ψ (1+d) ≠ 1)
    (x y : ZMod (p*d)) (hy : IsUnit y) : ‖term χ ψ x y‖ ≤ (p*d : ℝ) := by
  unfold term
  by_cases hx : IsUnit x
  · by_cases ha : IsUnit (x+y)
    · by_cases hb : IsUnit (x-y)
      · rw [norm_mul, norm_mul, norm_mul, mulChar_unit_norm χ hx,
          mulChar_unit_norm χ⁻¹ hy, one_mul, one_mul]
        exact_mod_cast transform_unit_product ψ ha hb
      · have hψ' : ψ⁻¹ (1+d) ≠ 1 := by rwa [MulChar.inv_apply_eq_inv', Ne, inv_eq_one]
        rw [transform_nonunit_zero hd ψ⁻¹ hψ' hb, mul_zero, norm_zero]
        positivity
    · rw [transform_nonunit_zero hd ψ hψ ha, mul_zero, zero_mul, norm_zero]
      positivity
  · rw [χ.map_nonunit hx, zero_mul, zero_mul, zero_mul, norm_zero]
    positivity

private theorem row_bound (ho : Odd p) (hd : ∃ k : ℕ, d = p ^ (k+1))
    (χ ψ : MulChar (ZMod (p*d)) ℂ) (y : ZMod (p*d)) (hy : IsUnit y) :
    ‖∑ x, term χ ψ x y‖ ≤ (p*d : ℝ)*(2*d) := by
  by_cases hψ : ψ (1+d) = 1
  · have hz (x : ZMod (p*d)) : term χ ψ x y = 0 := by
      by_cases hx : IsUnit (x+y)
      · rw [term, transform_unit_zero hd ψ hψ hx, mul_zero, zero_mul]
      · have hx' := not_ne_iff.mp (mt (unit_iff_residue hd (x+y)).mpr hx)
        rw [map_add] at hx'
        have hu : IsUnit (x-y) := by
          rw [unit_iff_residue hd, map_sub, eq_neg_of_add_eq_zero_left hx',
            neg_sub_left, ← two_mul]
          have hp : ¬p ∣ 2 := by
            intro ht
            have := Nat.le_of_dvd (by decide : 0 < 2) ht
            exact (by decide : ¬Odd 2)
              ((le_antisymm this (Fact.out : p.Prime).two_le) ▸ ho)
          exact neg_ne_zero.mpr (mul_ne_zero (by simpa using
            (mt (ZMod.natCast_eq_zero_iff 2 p).mp hp)) ((unit_iff_residue hd y).mp hy))
        have hψ' : ψ⁻¹ (1+d) = 1 := by rw [MulChar.inv_apply_eq_inv', hψ, inv_one]
        rw [term, transform_unit_zero hd ψ⁻¹ hψ' hu, mul_zero]
    simp only [hz, sum_const_zero, norm_zero]
    positivity
  · have h (r : ZMod p) : ‖part χ ψ y r‖ ≤ (d : ℝ)*(p*d) := by
      refine (norm_sum_le _ _).trans ?_
      have h := sum_le_card_nsmul ({x : ZMod (p*d) | residue x = r})
        (fun x => ‖term χ ψ x y‖) (p*d : ℝ) (fun x _ => term_bound hd χ ψ hψ x y hy)
      rwa [residue_card, nsmul_eq_mul] at h
    rw [← sum_fiberwise univ residue (fun x => term χ ψ x y)]
    change ‖∑ r, part χ ψ y r‖ ≤ _
    rw [← sum_filter_ne_zero]
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_card_nsmul _ _ ((d : ℝ)*(p*d)) (fun r _ => h r)).trans ?_
    rw [nsmul_eq_mul]
    have hc : (#{r : ZMod p | part χ ψ y r ≠ 0} : ℝ) ≤ 2 :=
      by exact_mod_cast part_count ho hd χ ψ hψ y hy
    exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (d : ℝ)*(p*d))).trans_eq
      (by ring)

/-- Only two residue classes per fixed second unit can contribute. -/
theorem higher_sum (ho : Odd p) (hd : ∃ k : ℕ, d = p ^ (k+1))
    (χ ψ : MulChar (ZMod (p*d)) ℂ) :
    ‖∑ x : ZMod (p*d), ∑ y, χ x * χ⁻¹ y * transform ψ (x+y) *
      transform (ψ⁻¹ : MulChar _ ℂ) (x-y)‖ ≤
      (p*d : ℝ) * ((p*d).totient : ℝ) * (2*d) := by
  change ‖∑ x, ∑ y, term χ ψ x y‖ ≤ _
  rw [sum_comm, ← sum_subset (subset_univ {y : ZMod (p*d) | IsUnit y})]
  · refine (norm_sum_le _ _).trans ?_
    refine (sum_le_card_nsmul _ _ ((p*d : ℝ)*(2*d))
      (fun y hy => row_bound ho hd χ ψ y (mem_filter.mp hy).2)).trans_eq ?_
    rw [unit_card, nsmul_eq_mul]
    ring
  · intro y hy hny
    have hnu : ¬ IsUnit y := fun h => hny (mem_filter.mpr ⟨hy,h⟩)
    simp [term, (χ⁻¹).map_nonunit hnu]

end A36.Mirror
