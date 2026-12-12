module

public import LeanPlayground.A36.Weight
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# A second valuation and a nonzero reduction

The first reduction took place in characteristic zero. We can now specialize
the prime subring modulo `p`. Rescaling by one nonzero coordinate before
taking residues ensures that the array is still nonzero. Its support may
shrink, which preserves the upper bounds used in the counting argument.
-/

@[expose] public section

namespace A36.ThreePrime

open IsLocalRing Finset

theorem weight_le_of_support {ι K L : Type*} [Fintype ι] [Zero K] [Zero L]
    {f : ι → K} {g : ι → L} (h : ∀ i, f i ≠ 0 → g i ≠ 0) :
    weight f ≤ weight g := by
  classical
  unfold weight
  exact card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _, h i (mem_filter.mp hi).2⟩)

variable {K : Type*} [Field K]

/-- Roots of unity are integral for every valuation. -/
theorem root_mem (V : ValuationSubring K) {n : ℕ} {ξ : K}
    (hn : 0 < n) (h : ξ ^ n = 1) : ξ ∈ V := by
  apply V.mem_of_valuation_le_one
  by_contra! hlt
  have hpow := one_lt_pow₀ hlt hn.ne'
  rw [← Valuation.map_pow, h, map_one] at hpow
  exact lt_irrefl _ hpow

variable [CharZero K] {p : ℕ} [Fact p.Prime]

/-- Extend the reduction of the copy of `ℤ` in `K` modulo `p`. -/
private theorem residue_char (K : Type*) [Field K] [CharZero K] :
    ∃ V : ValuationSubring K, CharP (ResidueField V) p := by
  let i := Int.castRingHom K
  let e : ℤ ≃+* i.range := RingEquiv.ofBijective i.rangeRestrict
    ⟨fun _ _ h => Int.cast_injective (α := K) (congrArg Subtype.val h),
      i.rangeRestrict_surjective⟩
  let f : i.range →+* ZMod p := (Int.castRingHom (ZMod p)).comp e.symm.toRingHom
  have hp : (p : i.range) ∈ RingHom.ker f := by
    rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
  obtain ⟨V, _, hV⟩ := Ideal.image_subset_nonunits_valuationSubring
    (A := i.range) _ (RingHom.ker_ne_top f)
  refine ⟨V, (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr ?_⟩
  rw [← map_natCast (residue V), residue_eq_zero_iff, ← V.coe_mem_nonunits_iff]
  exact hV ⟨_, hp, rfl⟩

/-- Simultaneously clear all denominators, retaining at least one unit. -/
theorem rescale_grid {m n : ℕ} [NeZero m] [NeZero n] (p : ℕ) [Fact p.Prime]
    (F : ZMod m → ZMod n → K) (hpos : ∃ r j, F r j ≠ 0) :
    ∃ (V : ValuationSubring K) (c : K) (f : ZMod m → ZMod n → V),
      CharP (ResidueField V) p ∧ c ≠ 0 ∧
      (∀ r j, ↑(f r j) = c * F r j) ∧ (∃ r j, residue V (f r j) ≠ 0) ∧
      (∀ r j, residue V (f r j) ≠ 0 → F r j ≠ 0) := by
  obtain ⟨V, hV⟩ := residue_char (p := p) K
  obtain ⟨r, j, h⟩ := hpos
  obtain ⟨⟨s, k⟩, _, hmax⟩ := univ.exists_max_image
    (fun x : ZMod m × ZMod n => V.valuation (F x.1 x.2)) univ_nonempty
  have hk : 0 < V.valuation (F s k) :=
    (V.valuation.pos_iff.mpr h).trans_le (hmax (r, j) (mem_univ _))
  have hn := V.valuation.pos_iff.mp hk
  have hint (a b) : F a b / F s k ∈ V := by
    apply V.mem_of_valuation_le_one
    rw [Valuation.map_div, div_le_one₀ hk]
    exact hmax (a, b) (mem_univ _)
  let f := fun a b => (⟨F a b / F s k, hint a b⟩ : V)
  refine ⟨V, (F s k)⁻¹, f, hV, inv_ne_zero hn, fun a b => ?_, ⟨s, k, ?_⟩, ?_⟩
  · exact (div_eq_mul_inv _ _).trans (mul_comm _ _)
  · have hf : f s k = 1 := Subtype.ext (div_self hn)
    rw [hf, map_one]
    exact one_ne_zero
  · intro a b hne hzero
    have hf : f a b = 0 := Subtype.ext (by
      change F a b / F s k = 0
      rw [hzero, zero_div])
    exact hne (by rw [hf, map_zero])

/-- The normalization used for three rows. -/
theorem rescale {n : ℕ} [NeZero n] (p : ℕ) [Fact p.Prime]
    (F : ZMod 3 → ZMod n → K) (hpos : ∃ r j, F r j ≠ 0) :
    ∃ (V : ValuationSubring K) (c : K) (f : ZMod 3 → ZMod n → V),
      CharP (ResidueField V) p ∧ c ≠ 0 ∧
      (∀ r j, ↑(f r j) = c * F r j) ∧ (∃ r j, residue V (f r j) ≠ 0) ∧
      (∀ r j, residue V (f r j) ≠ 0 → F r j ≠ 0) :=
  rescale_grid p F hpos

end A36.ThreePrime
