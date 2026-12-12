module

public import LeanPlayground.A36.ThreePrime.Leading

/-!
# Reciprocal pairing at each valuation level

Fix a nonzero scale `s`. Reduce each entry at the valuation of `s`
after dividing by `s`, and set the remaining entries to zero.
A test vector and its Fourier transform may be supported anywhere
at or above the respective thresholds. The pairing only sees terms
at the threshold, since terms strictly above it vanish on reduction.

At a maximum the two reduced layers are Fourier transforms of one
another. The resulting identity applies to every test vector whose
two supports lie inside the corresponding supports of the maximum.
-/

@[expose] public section

namespace A36

open Finset IsLocalRing ThreePrime

variable (V : ValuationSubring ℂ)

/-- The leading coefficient at a fixed scale. A strict inequality in
either direction gives zero. -/
noncomputable def layer (s x : ℂ) : ResidueField V :=
  if h : V.valuation (x / s) ≤ 1 then PrimePower.reduce V (x / s) h else 0

theorem layer_ne_zero_iff {s : ℂ} (hs : s ≠ 0) (x : ℂ) :
    layer V s x ≠ 0 ↔ V.valuation x = V.valuation s := by
  unfold layer
  split
  · rw [PrimePower.reduce_ne_zero_iff, Valuation.map_div,
      div_eq_one_iff_eq (V.valuation.pos_iff.mpr hs).ne']
  · rename_i h
    exact iff_of_false (not_not.mpr rfl) fun he => h (by
      rw [Valuation.map_div, he, div_self (V.valuation.pos_iff.mpr hs).ne'])

private theorem layer_coe (s x : ℂ) (a : V) (ha : (a : ℂ) = x / s) :
    layer V s x = residue V a := by
  have h : V.valuation (x / s) ≤ 1 := ha ▸ V.valuation_le_one a
  rw [layer, dite_eq_left h]
  exact congrArg (residue V) (Subtype.ext ha.symm)

theorem layer_swap {s x : ℂ} (hs : s ≠ 0) (hx : x ≠ 0) :
    layer V x s = (layer V s x)⁻¹ := by
  by_cases h : V.valuation x = V.valuation s
  · have h₁ : V.valuation (x / s) ≤ 1 := by
      rw [Valuation.map_div, div_le_one₀ (V.valuation.pos_iff.mpr hs), h]
    have h₂ : V.valuation (s / x) ≤ 1 := by
      rw [Valuation.map_div, div_le_one₀ (V.valuation.pos_iff.mpr hx), h]
    let a : V := ⟨x / s, (V.valuation_le_one_iff _).mp h₁⟩
    let b : V := ⟨s / x, (V.valuation_le_one_iff _).mp h₂⟩
    have hab : a * b = 1 := by
      apply V.subtype_injective
      rw [map_mul, map_one]
      change x / s * (s / x) = 1
      rw [div_mul_div_cancel₀ hs, div_self hx]
    rw [layer_coe V s x a rfl, layer_coe V x s b rfl]
    exact (inv_eq_of_mul_eq_one_right (by rw [← map_mul, hab, map_one])).symm
  · have ha := not_ne_iff.mp (mt (layer_ne_zero_iff V hs x).mp h)
    have hb := not_ne_iff.mp (mt (layer_ne_zero_iff V hx s).mp (Ne.symm h))
    rw [ha, hb, inv_zero]

/-- Lift test coordinates before taking their ratios. For a nonzero test
coordinate, the reciprocal of the denominator after scaling is integral. -/
private theorem ratio_sum {ι : Type*} [Fintype ι] (s : ℂ) (hs : s ≠ 0)
    (c : ResidueField V) (L : ResidueField V →+ V) (hL : ∀ y, residue V (L y) = c * y)
    (z : ι → ℂ) (hz : ∀ j, z j ≠ 0) (g : ι → ResidueField V)
    (hg : ∀ j, g j ≠ 0 → V.valuation s ≤ V.valuation (z j)) :
    ∃ a : V, (a : ℂ) = s * ∑ j, (L (g j) : ℂ) / z j ∧
      residue V a = c * ∑ j, g j / layer V s (z j) := by
  have aux (j : ι) : ∃ a : V, (a : ℂ) = s * ((L (g j) : ℂ) / z j) ∧
      residue V a = c * (g j / layer V s (z j)) := by
    by_cases h : g j = 0
    · exact ⟨0, by simp [h], by simp [h]⟩
    have hv : V.valuation (s / z j) ≤ 1 := by
      rw [Valuation.map_div, div_le_one₀ (V.valuation.pos_iff.mpr (hz j))]
      exact hg j h
    let b : V := ⟨s / z j, (V.valuation_le_one_iff _).mp hv⟩
    refine ⟨L (g j) * b, ?_, ?_⟩
    · change V.subtype (L (g j) * b) = _
      rw [map_mul]
      change (L (g j) : ℂ) * (s / z j) = _
      rw [← mul_div_assoc, mul_comm _ s, mul_div_assoc]
    · rw [map_mul, hL, ← layer_coe V (z j) s b rfl, layer_swap V hs (hz j), mul_assoc,
        div_eq_mul_inv]
  choose a ha hr using aux
  refine ⟨∑ j, a j, ?_, ?_⟩
  · change V.subtype _ = _
    rw [map_sum, Finset.mul_sum]
    exact sum_congr rfl fun j _ => ha j
  · rw [map_sum, Finset.mul_sum]
    exact sum_congr rfl fun j _ => hr j

variable {n : ℕ} [NeZero n] {z : ZMod n → ℂ} [CharZero (ResidueField V)]

/-- Test both layers at scale `s` by any residue vector whose two
supports do not meet lower levels. Division by a zero layer entry
contributes zero, so the equality uses just the exact level sets. -/
theorem layer_pairing (hz : ∀ j, ‖z j‖ = 1) (hu : Uniform z)
    (s : ℂ) (hs : s ≠ 0) (g : ZMod n → ResidueField V)
    (hg : ∀ j, g j ≠ 0 → V.valuation s ≤ V.valuation (z j))
    (hG : ∀ j, reducedDFT V g j ≠ 0 → V.valuation s ≤ V.valuation (transform z j)) :
    ∑ j, g j / layer V s (z j) =
      ∑ j, reducedDFT V g j / layer V s (transform z j) := by
  obtain ⟨c, L, hc, hL, hM⟩ := Balance.equivariant_lift V n (NeZero.pos n)
  have hm (j : ZMod n) : charLift V j ^ n = 1 := by
    apply V.subtype_injective
    rw [map_pow, map_one]
    exact char_power _
  have he (i : ZMod n) : (L (reducedDFT V g i) : ℂ) =
      transform (fun j => (L (g j) : ℂ)) i := by
    change V.subtype (L (reducedDFT V g i)) = _
    rw [reducedDFT, map_sum, map_sum, transform]
    refine sum_congr rfl fun j _ => ?_
    rw [hM _ (hm _), map_mul V.subtype, mul_comm]
    rfl
  have hz' (j : ZMod n) : z j ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  obtain ⟨a, ha, hca⟩ := ratio_sum V s hs c L hL z hz' g hg
  obtain ⟨b, hb, hcb⟩ := ratio_sum V s hs c L hL (transform z) (transform_ne_zero hz hu)
    (reducedDFT V g) hG
  have hab : a = b := by
    apply V.subtype_injective
    change (a : ℂ) = (b : ℂ)
    rw [ha, hb, ratio_pairing hz hu (fun j => (L (g j) : ℂ))]
    simp_rw [he]
  rw [hab, hcb] at hca
  exact mul_left_cancel₀ hc hca.symm

omit [CharZero (ResidueField V)] in
/-- The top layer of a Fourier transform is computed over the residue field. -/
theorem transform_layer (s : ℂ) (hs : s ≠ 0)
    (hm : ∀ j, V.valuation (z j) ≤ V.valuation s) (i : ZMod n) :
    reducedDFT V (fun j => layer V s (z j)) i = layer V s (transform z i) := by
  have hv (j) : V.valuation (z j / s) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (V.valuation.pos_iff.mpr hs)]
    exact hm j
  let Z : ZMod n → V := fun j => ⟨z j / s, (V.valuation_le_one_iff _).mp (hv j)⟩
  let w : V := ∑ j, charLift V (i*j) * Z j
  have hw : (w : ℂ) = transform z i / s := by
    change V.subtype (∑ j, charLift V (i*j) * Z j) = _
    rw [map_sum, transform, sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, mul_comm (z j), mul_div_assoc]
    rfl
  rw [layer_coe V s _ w hw, reducedDFT]
  unfold w
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul, layer_coe V s _ (Z j) rfl]

/-- At a maximum, all perturbations preserving the two supports obey
the reciprocal identity. -/
theorem top_pairing (hz : ∀ j, ‖z j‖ = 1) (hu : Uniform z)
    (s : ℂ) (hs : s ≠ 0) (hm : ∀ j, V.valuation (z j) ≤ V.valuation s)
    (g : ZMod n → ResidueField V)
    (hg : ∀ j, g j ≠ 0 → layer V s (z j) ≠ 0)
    (hG : ∀ j, reducedDFT V g j ≠ 0 → reducedDFT V (fun k => layer V s (z k)) j ≠ 0) :
    ∑ j, g j / layer V s (z j) =
      ∑ j, reducedDFT V g j / reducedDFT V (fun k => layer V s (z k)) j := by
  simp_rw [transform_layer V s hs hm] at hG ⊢
  exact layer_pairing V hz hu s hs g
    (fun j hj => ((layer_ne_zero_iff V hs _).mp (hg j hj)).ge)
    (fun j hj => ((layer_ne_zero_iff V hs _).mp (hG j hj)).ge)

end A36
