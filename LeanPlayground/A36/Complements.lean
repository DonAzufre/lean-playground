module

public import LeanPlayground.A36.Cuts

/-! # Complementary Fourier supports

The values of a finite vector and of its transform form a finite set.
Choose the first valuation level above the threshold in this joint set.
Taking reciprocals then exchanges the two sides of the cut in both domains.
-/

@[expose] public section

namespace A36

open Finset ThreePrime IsLocalRing

private theorem inverse_threshold (V : ValuationSubring ℂ) (S : Finset ℂ) (x : ℂ)
    (hx : ∃ y ∈ S, V.valuation x < V.valuation y) :
    ∃ a : ℂ, ∀ y ∈ S, y ≠ 0 →
      (V.valuation a < V.valuation y⁻¹ ↔ ¬ V.valuation x < V.valuation y) := by
  classical
  let T := S.filter fun y => V.valuation x < V.valuation y
  have hT : T.Nonempty := by
    obtain ⟨y, hy, hxy⟩ := hx
    exact ⟨y, mem_filter.mpr ⟨hy, hxy⟩⟩
  obtain ⟨b, hb, hmin⟩ := T.exists_min_image V.valuation hT
  have hxb := (mem_filter.mp hb).2
  refine ⟨b⁻¹, fun y hy hy0 => ?_⟩
  rw [Valuation.map_inv, Valuation.map_inv,
    inv_lt_inv₀ (zero_le.trans_lt hxb) (V.valuation.pos_iff.mpr hy0), ← not_le]
  exact not_congr ⟨fun h => hxb.trans_le h, fun h => hmin y (mem_filter.mpr ⟨hy, h⟩)⟩

/-- Every nonempty upper cut of an even, flat phase vector and its transform
has a complementary realization, with the Fourier weight preserved on each side. -/
theorem complementary_cut {n : ℕ} [NeZero n] (V : ValuationSubring ℂ)
    [CharZero (ResidueField V)] (z : ZMod n → ℂ) (hz : ∀ j, ‖z j‖ = 1)
    (hs : ∀ j, z (-j) = z j) (hu : Uniform z) (x : ℂ)
    (hx : ∃ j, V.valuation x < V.valuation (z j)) :
    ∃ f g : ZMod n → ℂ, (∀ j, f (-j) = f j) ∧ (∀ j, g (-j) = g j) ∧
      weight f = weight (transform f) ∧ weight g = weight (transform g) ∧
      (∀ j, f j ≠ 0 ↔ V.valuation x < V.valuation (z j)) ∧
      (∀ j, g j ≠ 0 ↔ f j = 0) ∧ (∀ j, transform g j ≠ 0 ↔ transform f j = 0) := by
  classical
  let S := univ.image z ∪ univ.image (transform z)
  have hS (j) : z j ∈ S := mem_union_left _ (mem_image_of_mem _ (mem_univ j))
  have hT (j) : transform z j ∈ S := mem_union_right _ (mem_image_of_mem _ (mem_univ j))
  obtain ⟨i, hi⟩ := hx
  obtain ⟨a, ha⟩ := inverse_threshold V S x ⟨z i, hS i, hi⟩
  have hs' (j) : (z (-j))⁻¹ = (z j)⁻¹ := by rw [hs]
  obtain ⟨f, fs, fw, hf, hF⟩ := fourier_cut V z hz hs hu x
  obtain ⟨g, gs, gw, hg, hG⟩ := fourier_cut V (fun j => (z j)⁻¹)
    (fun j => by simp [hz]) hs' (uniform_inv z hz hu) a
  refine ⟨f, g, fs, gs, fw, gw, hf, fun j => ?_, fun j => ?_⟩
  · have hj : z j ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
    rw [hg, ha _ (hS j) hj, ← hf, not_ne_iff]
  · have hn : V.valuation (n : ℂ) = 1 := by
      have h : IsUnit (n : V) := by
        rw [← residue_ne_zero_iff_isUnit, map_natCast]
        exact Nat.cast_ne_zero.mpr (NeZero.ne n)
      exact (V.valuation_eq_one_iff _).mp h
    have hj := ha _ (hT j) (transform_ne_zero hz hu j)
    rw [inverse_transform hz hu j, transform_even hs' j, Valuation.map_div, hn, div_one] at hj
    rw [hG, hj, ← hF, not_ne_iff]

end A36
