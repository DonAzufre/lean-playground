module

public import LeanPlayground.A36.PrimePower.Reduction
public import LeanPlayground.A36.Weight
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Preserving support size at the maximal valuation

A characteristic-zero residue map admits an additive section. Averaging
that section over a cyclic group gives a lift commuting with the Fourier
matrix. Pairing the lift with the reciprocal vector counts positions at
the maximum in the original vector and its Fourier transform.
-/

@[expose] public section

namespace A36.Balance

open IsLocalRing Finset Algebra

/-- Send a given transcendental number into the maximal ideal while
retaining a characteristic-zero residue field. -/
theorem specializeZero {x : ℂ} (hx : Transcendental ℚ x) :
    ∃ V : ValuationSubring ℂ, CharZero (ResidueField V) ∧ V.valuation x < 1 := by
  let f : ℚ[x] →ₐ[ℚ] ℚ := adjoin.evalOfTranscendental x hx 0
  have hx0 : (x : ℚ[x]) ∈ RingHom.ker f := by
    rw [RingHom.mem_ker, ← Polynomial.aeval_X (R := ℚ) (x : ℚ[x])]
    exact (adjoin.evalOfTranscendental_aeval x hx (0 : ℚ)).trans (Polynomial.aeval_X _)
  obtain ⟨V, hle, hV⟩ := Ideal.image_subset_nonunits_valuationSubring
    (A := (ℚ[x]).toSubring) _ (RingHom.ker_ne_top f)
  refine ⟨V, ?_, V.mem_nonunits_iff.mp (hV ⟨_, hx0, rfl⟩)⟩
  let ι : ℚ →+* ResidueField V :=
    (residue V).comp ((Subring.inclusion hle).comp (algebraMap ℚ ℚ[x]))
  refine ⟨fun m n h => Nat.cast_injective (R := ℚ) (ι.injective ?_)⟩
  rwa [map_natCast, map_natCast]

variable {K : Type*} [Field K] [CharZero K] (V : ValuationSubring K)
  [CharZero (ResidueField V)]

private theorem rat_mem (q : ℚ) : algebraMap ℚ K q ∈ V := by
  have hd : IsUnit (q.den : V) := by
    rw [← residue_ne_zero_iff_isUnit, map_natCast]
    exact Nat.cast_ne_zero.mpr q.den_ne_zero
  have he : V.valuation (q.den : K) = 1 := (V.valuation_eq_one_iff _).mp hd
  change (q : K) ∈ V
  rw [Rat.cast_def, ← V.valuation_le_one_iff, Valuation.map_div, he, div_one]
  exact V.valuation_le_one (q.num : V)

private theorem additive_section :
    ∃ s : ResidueField V →+ V, ∀ x, residue V (s x) = x := by
  let u : ℚ →+* V := (algebraMap ℚ K).codRestrict V.toSubring (rat_mem V)
  let : Module ℚ V := Module.compHom V u
  let : Module ℚ (ResidueField V) := Module.compHom _ ((residue V).comp u)
  let π : V →ₗ[ℚ] ResidueField V :=
    { (residue V).toAddMonoidHom with
      map_smul' := fun q x => map_mul (residue V) (u q) x }
  have hπ : Function.Surjective π := residue_surjective
  obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ)
  exact ⟨s.toAddMonoidHom, fun x => LinearMap.congr_fun hs x⟩

/-- Average a section over the finite group of roots of unity. Its
reduction is a nonzero scalar times the identity. -/
private theorem equivariant_lift (n : ℕ) (hn : 0 < n) :
    ∃ (c : ResidueField V) (L : ResidueField V →+ V), c ≠ 0 ∧
      (∀ x, residue V (L x) = c * x) ∧
      ∀ (a : V), a ^ n = 1 → ∀ x, L (residue V a * x) = a * L x := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  let G := rootsOfUnity n V
  let _ : Fintype G := Fintype.ofFinite _
  obtain ⟨s, hs⟩ := additive_section V
  let L : ResidueField V →+ V :=
    { toFun := fun x => ∑ u : G, (↑u.val⁻¹ : V) * s (residue V u.val * x)
      map_zero' := by simp
      map_add' := by intros; simp [mul_add, Finset.sum_add_distrib] }
  have hL (x) : L x = ∑ u : G, (↑u.val⁻¹ : V) * s (residue V u.val * x) := rfl
  refine ⟨Fintype.card G, L, Nat.cast_ne_zero.mpr Fintype.card_pos.ne', fun x => ?_, ?_⟩
  · rw [hL, map_sum]
    have h (u : G) :
        residue V ((↑u.val⁻¹ : V) * s (residue V u.val * x)) = x := by
      rw [map_mul, hs, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
    rw [sum_congr rfl (fun u _ => h u), sum_const, card_univ, nsmul_eq_mul]
  · intro a ha x
    let b : G := rootsOfUnity.mkOfPowEq a ha
    rw [hL, hL, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight b) _ _ fun u => ?_
    have he : (↑b.val : V) = a := rfl
    change (↑u.val⁻¹ : V) * s (residue V u.val * (residue V a * x)) =
      a * ((↑(u.val * b.val)⁻¹ : V) * s (residue V (↑(u.val * b.val) : V) * x))
    rw [← he, ← mul_assoc, ← map_mul, ← Units.val_mul, ← mul_assoc, mul_inv_rev,
      Units.val_mul b.val⁻¹ u.val⁻¹, ← mul_assoc, Units.mul_inv, one_mul]

omit [CharZero K] [CharZero (ResidueField V)] in
/-- A lifted vector divided coordinatewise by the original vector reduces
to a constant on the support and to zero elsewhere. -/
private theorem count_lift {ι : Type*} [Fintype ι] (c : ResidueField V)
    (L : ResidueField V →+ V) (hL : ∀ x, residue V (L x) = c * x)
    (z : ι → V) (hz : ∀ i, (z i : K) ≠ 0) :
    ∃ t : V, (t : K) = ∑ i, (L (residue V (z i)) : K) / (z i : K) ∧
      residue V t = (weight (fun i => residue V (z i)) : ResidueField V) * c := by
  classical
  have aux (x : V) : ∃ y : V, y * x = L (residue V x) ∧
      residue V y = if residue V x ≠ 0 then c else 0 := by
    by_cases h : residue V x ≠ 0
    · have hu := (residue_ne_zero_iff_isUnit _).mp h
      have he : L (residue V x) * (↑hu.unit⁻¹ : V) * x = L (residue V x) := by
        rw [mul_assoc, show (↑hu.unit⁻¹ : V) * x = 1 from hu.unit.inv_mul, mul_one]
      refine ⟨_, he, ?_⟩
      rw [ite_eq_left h]
      apply mul_right_cancel₀ h
      rw [← map_mul, he, hL]
    · refine ⟨0, ?_, ?_⟩
      · rw [zero_mul, not_ne_iff.mp h, map_zero]
      · rw [ite_eq_right h, map_zero]
  choose y hy hres using aux
  refine ⟨∑ i, y (z i), ?_, ?_⟩
  · change V.subtype _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => (eq_div_iff (hz i)).mpr ?_
    exact (map_mul V.subtype (y (z i)) (z i)).symm.trans (congrArg V.subtype (hy (z i)))
  · rw [map_sum]
    simp_rw [hres]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl

/-- The reciprocal pairing transfers equality of support sizes after
reduction, for any matrix whose entries are roots of unity. -/
theorem balance {ι : Type*} [Fintype ι] (V : ValuationSubring ℂ)
    [CharZero (ResidueField V)] (z : ι → V) (hz : ∀ i, z i ≠ 0)
    (M : ι → ι → V) (n : ℕ) (hn : 0 < n) (hm : ∀ i j, M i j ^ n = 1)
    (hw : ∀ i, (∑ j, (M i j : ℂ) * (z j : ℂ)) ≠ 0)
    (hpair : ∀ v : ι → ℂ, ∑ i, v i / (z i : ℂ) =
      ∑ i, (∑ j, (M i j : ℂ) * v j) / (∑ j, (M i j : ℂ) * (z j : ℂ))) :
    weight (fun i => residue V (z i)) = weight (fun i => ∑ j, residue V (M i j) * residue V (z j)) := by
  obtain ⟨c, L, hc, hL, hM⟩ := equivariant_lift V n hn
  let w := fun i => ∑ j, M i j * z j
  have hw' (i) : V.subtype (w i) = ∑ j, (M i j : ℂ) * (z j : ℂ) := by
    simp only [w, map_sum, map_mul, ValuationSubring.subtype_apply]
  have hwL (i) : V.subtype (L (residue V (w i))) =
      ∑ j, (M i j : ℂ) * (L (residue V (z j)) : ℂ) := by
    dsimp only [w]
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, hM _ (hm i j), map_mul]
    rfl
  obtain ⟨a, ha, hca⟩ := count_lift V c L hL z (fun i => (map_ne_zero_iff V.subtype
    V.subtype_injective).mpr (hz i))
  obtain ⟨b, hb, hcb⟩ := count_lift V c L hL w (fun i h => hw i ((hw' i).symm.trans h))
  have hab : a = b := by
    apply V.subtype_injective
    change (a : ℂ) = (b : ℂ)
    rw [ha, hb, hpair]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg₂ (· / ·) (hwL i).symm (hw' i).symm
  rw [hab, hcb] at hca
  have h := Nat.cast_injective (R := ResidueField V) (mul_right_cancel₀ hc hca.symm)
  simpa only [w, map_sum, map_mul] using h

end A36.Balance
