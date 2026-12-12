module

public import LeanPlayground.A36.Balance
public import LeanPlayground.A36.Face
public import Mathlib.Algebra.BigOperators.Field
public import LeanPlayground.A36.ThreePrime.Thin
public import LeanPlayground.A36.ThreePrime.Root

/-! # An equal-weight support obstruction valid for any cycle

The reduced vector and its transform have the same support size.
The sparse orientation also works on all subgroups simultaneously.
-/

@[expose] public section

namespace A36.ThreePrime

open IsLocalRing Finset

variable {n : ℕ} [NeZero n]

theorem weight_equiv {ι κ K : Type*} [Fintype ι] [Fintype κ] [Zero K]
    (f : ι → K) (g : κ → K) (e : ι ≃ κ) (he : ∀ i, f i = g (e i)) :
    weight f = weight g := by
  classical
  simp only [weight, card_filter]
  exact Fintype.sum_equiv e _ _ (fun i => by simp only [he])

theorem char_power (j : ZMod n) : character j ^ n = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    AddChar.map_zero_eq_one]

noncomputable def charLift (V : ValuationSubring ℂ) (i : ZMod n) : V :=
  ⟨character i, root_mem V (NeZero.pos n) (char_power i)⟩

noncomputable def reducedDFT (V : ValuationSubring ℂ)
    (f : ZMod n → ResidueField V) (i : ZMod n) : ResidueField V :=
  ∑ j, residue V (charLift V (i*j)) * f j

theorem reducedDFT_even (V : ValuationSubring ℂ)
    (f : ZMod n → ResidueField V) (hs : ∀ j, f (-j) = f j) (i : ZMod n) :
    reducedDFT V f (-i) = reducedDFT V f i := by
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun j => ?_
  rw [Equiv.neg_apply, hs, mul_neg, neg_mul]

/-- Keep the extreme layer on both sides of the Fourier transform. The
frequency support is recorded pointwise, so different layers can be compared. -/
theorem top_reduction (V : ValuationSubring ℂ) [CharZero (ResidueField V)]
    (s : ℝ) (hmix : Uniform (phase (n := n) s)) (b : ZMod n)
    (hb : ∀ j : ZMod n, V.valuation (phase s j) ≤ V.valuation (phase s b)) :
    ∃ f : ZMod n → ResidueField V, (∀ j, f (-j) = f j) ∧
      weight f = weight (reducedDFT V f) ∧
      (∀ j, f j ≠ 0 ↔ V.valuation (phase s j) = V.valuation (phase s b)) ∧
      ∀ j, reducedDFT V f j ≠ 0 →
        V.valuation (transform (phase s) j) = V.valuation (phase s b) := by
  let z := phase (n := n) s
  have hzb : z b ≠ 0 := phase_ne_zero s b
  have hv (j) : V.valuation (z j / z b) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (V.valuation.pos_iff.mpr hzb)]
    exact hb j
  let Z : ZMod n → V := fun j => ⟨z j / z b, (V.valuation_le_one_iff _).mp (hv j)⟩
  let f := fun j => residue V (Z j)
  have hf (j) : f j ≠ 0 ↔ V.valuation (z j) = V.valuation (z b) := by
    change PrimePower.reduce V _ (hv j) ≠ 0 ↔ _
    rw [PrimePower.reduce_ne_zero_iff, Valuation.map_div,
      div_eq_one_iff_eq (V.valuation.pos_iff.mpr hzb).ne']
  refine ⟨f, ?_, ?_, hf, ?_⟩
  · intro j
    exact congrArg (residue V) (show Z (-j) = Z j from
      Subtype.ext (congrArg (· / z b) (phase_neg s j)))
  · obtain ⟨hne, hpair⟩ := pairing z (norm_phase s) hmix
    let M := fun i j : ZMod n => charLift V (i*j)
    have he (i) : (∑ j, (M i j : ℂ) * (Z j : ℂ)) =
        (∑ j, character (i*j) * z j) / z b := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => (mul_div_assoc _ _ _).symm
    refine Balance.balance V Z ?_ M n (NeZero.pos n) ?_ ?_ ?_
    · intro j hj
      have hzj : z j / z b ≠ 0 := div_ne_zero (phase_ne_zero s j) hzb
      exact hzj (congrArg V.subtype hj)
    · intro i j
      apply V.subtype_injective
      rw [map_pow, map_one]
      exact char_power _
    · intro i
      rw [he]
      exact div_ne_zero (hne i) hzb
    · intro v
      change ∑ j, v j / (z j / z b) = _
      simp_rw [he, div_div_eq_mul_div]
      simp_rw [mul_div_right_comm (v _) (z b), mul_div_right_comm (∑ _, _) (z b)]
      rw [← sum_mul, ← sum_mul, hpair]
      rfl
  · intro j hj
    let y : V := ∑ k, charLift V (j*k) * Z k
    have hr : residue V y ≠ 0 := by
      simpa only [reducedDFT, f, y, map_sum, map_mul] using hj
    have hy : V.valuation (y : ℂ) = 1 :=
      (V.valuation_eq_one_iff y).mp ((residue_ne_zero_iff_isUnit y).mp hr)
    have he : (y : ℂ) = transform z j / z b := by
      change V.subtype (∑ k, charLift V (j*k) * Z k) = _
      rw [map_sum, transform, sum_div]
      refine sum_congr rfl fun k _ => ?_
      rw [map_mul, mul_comm (z k), mul_div_assoc]
      rfl
    rw [he, Valuation.map_div, div_eq_one_iff_eq (V.valuation.pos_iff.mpr hzb).ne'] at hy
    exact hy

/-- An exact mixing time with a transcendental coordinate forces a
nonzero, even vector over a field of characteristic zero with equal
Fourier weight. The flipped time permits the same half-density bound
on every subset of positions with unit product. -/
theorem leading (hn : 1 < n) (t : ℝ) (hu : Uniform (phase (n := n) t))
    (i : ZMod n) (hi : Transcendental ℚ (phase t i)) :
    ∃ (V : ValuationSubring ℂ) (_ : CharZero (ResidueField V))
      (f : ZMod n → ResidueField V) (s : ℝ),
      (∃ j, f j ≠ 0) ∧ (∀ j, f (-j) = f j) ∧ weight f = weight (reducedDFT V f) ∧
      (∀ d : ZMod n → ℤ, (∀ j, f j = 0 → d j = 0) →
        ∑ j, (d j : ℝ) * eigenvalue j = 0 → ∑ j, d j = 0) ∧
      ∀ (ι : Type) [Fintype ι] (e : ι → ZMod n), (∏ j, phase s (e j)) = 1 →
        2 * weight (fun j => f (e j)) ≤ Fintype.card ι := by
  obtain ⟨V, h0, hi⟩ := Balance.specializeZero hi
  obtain ⟨s, a, b, hmix, ha, hb, hlt, hp⟩ := orient V t hu i hi hn
  let z := phase (n := n) s
  have hzb : z b ≠ 0 := phase_ne_zero s b
  obtain ⟨f, hs, hw, hf, -⟩ := top_reduction V s hmix b hb
  refine ⟨V, h0, f, s, ⟨b, (hf b).mpr rfl⟩, hs, hw, ?_, ?_⟩
  · apply face s V f b hf
    by_contra! h
    have hlt' := mul_lt_mul_of_pos_right hlt (V.valuation.pos_iff.mpr hzb)
    exact hlt'.not_ge (((mul_le_mul_of_nonneg_right h zero_le).trans (by rwa [one_mul])).trans hp)
  · intro ι _ e h
    exact thin V z a b ha hlt hp (phase_ne_zero s a) f hf e h

end A36.ThreePrime
