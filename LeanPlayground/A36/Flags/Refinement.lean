module

public import LeanPlayground.A36.Flags.Valuation
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# Refining a valuation by one on its residue field

A family on one nontrivial level with independent normalized residues
can be separated by a finer valuation. Strict comparisons between
different old levels persist.
-/

@[expose] public noncomputable section

namespace A36.Flags

open IsLocalRing Finset

variable {K : Type} [Field K]

theorem refine_le {V W : ValuationSubring K} (hw : W ≤ V) {a b : K}
    (h : W.valuation a ≤ W.valuation b) : V.valuation a ≤ V.valuation b := by
  obtain ⟨u,hu⟩ := (W.valuation_le_iff _ _).mp h
  exact (V.valuation_le_iff _ _).mpr ⟨⟨u, hw u.property⟩,hu⟩

theorem refine_lt {V W : ValuationSubring K} (hw : W ≤ V) {a b : K}
    (h : V.valuation a < V.valuation b) : W.valuation a < W.valuation b :=
  lt_of_not_ge fun he => h.not_ge (refine_le hw he)

private theorem compose (V : ValuationSubring K) [CharZero (ResidueField V)]
    (U : ValuationSubring (ResidueField V)) [CharZero (ResidueField U)] :
    ∃ W : ValuationSubring K, W ≤ V ∧ CharZero (ResidueField W) ∧
      ∀ a b : V, W.valuation a = W.valuation b →
        U.valuation (residue V a) = U.valuation (residue V b) := by
  let S := (U.toSubring.comap (residue V)).map V.subtype
  have mem (a : V) : (a : K) ∈ S ↔ residue V a ∈ U := by
    refine ⟨?_,fun h => ⟨a,h,rfl⟩⟩
    rintro ⟨b,hb,he⟩
    exact V.subtype_injective he ▸ (show residue V b ∈ U from hb)
  have small (x : K) (hx : V.valuation x < 1) : x ∈ S := by
    let a : V := ⟨x,(V.valuation_le_one_iff _).mp hx.le⟩
    apply (mem a).mpr
    rw [(residue_eq_zero_iff _).mpr ((V.valuation_lt_one_iff _).mpr hx)]
    exact U.zero_mem
  have cov (x : K) : x ∈ S ∨ x⁻¹ ∈ S := by
    rcases lt_trichotomy (V.valuation x) 1 with h|h|h
    · exact .inl (small x h)
    · let a : V := ⟨x,(V.valuation_le_one_iff _).mp h.le⟩
      obtain ⟨u,hu⟩ := (V.valuation_eq_one_iff a).mpr h
      have he : (u.val : K) = x := congrArg V.subtype hu
      rw [← he]
      have hi : ((u⁻¹).val : K) = (u.val : K)⁻¹ := by
        exact eq_inv_of_mul_eq_one_left (by exact congrArg V.subtype u.inv_val)
      rw [← hi, mem, mem]
      have hr : residue V (u⁻¹).val = (residue V u.val)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← map_mul]; simp
      rw [hr]
      exact U.mem_or_inv_mem _
    · exact .inr (small _ (by rw [Valuation.map_inv]; exact inv_lt_one_of_one_lt₀ h))
  let W := ValuationSubring.ofSubring S cov
  have hw : W ≤ V := by
    rintro _ ⟨a,_,rfl⟩
    exact a.property
  let φ : W →+* U := ((residue V).comp (W.inclusion V hw)).codRestrict U.toSubring
    fun a => (mem (W.inclusion V hw a)).mp a.property
  have unit (u : Wˣ) : U.valuation (residue V (W.inclusion V hw u.val)) = 1 :=
    (U.valuation_eq_one_iff (φ u.val)).mp (u.isUnit.map φ.toMonoidHom)
  refine ⟨W,hw,?_,?_⟩
  · refine ⟨fun m n h => ?_⟩
    by_contra hmn
    have hzero : residue W ((m:W) - n) = 0 := by simp [h]
    have hV : (m : ResidueField V) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn)
    have hU : IsUnit ((m : U) - n) := by
      rw [← residue_ne_zero_iff_isUnit, map_sub, map_natCast, map_natCast]
      exact sub_ne_zero.mpr (by exact_mod_cast hmn)
    have hv := (W.valuation_lt_one_iff _).mp ((residue_eq_zero_iff _).mp hzero)
    let x := (m:K) - n
    have hu : IsUnit ((m:V) - n) := by
      rw [← residue_ne_zero_iff_isUnit, map_sub, map_natCast, map_natCast]
      exact hV
    obtain ⟨u,heu⟩ := hu
    have he : (u.val : K) = x := by
      rw [heu]; simp [x]
    have hinv : (x⁻¹ : K) ∈ S := by
      have hi : ((u⁻¹).val : K) = x⁻¹ := by
        rw [← he]
        apply eq_inv_of_mul_eq_one_left
        exact congrArg V.subtype u.inv_val
      rw [← hi, mem]
      apply (U.valuation_le_one_iff _).mp
      have hi' : residue V (u⁻¹).val = (residue V u.val)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← map_mul]; simp
      rw [hi', Valuation.map_inv, heu, map_sub, map_natCast, map_natCast]
      have hvu := (U.valuation_eq_one_iff _).mp hU
      change U.valuation (U.subtype ((m:U) - n)) = 1 at hvu
      rw [map_sub, map_natCast, map_natCast] at hvu
      simp [hvu]
    have hle := (W.valuation_le_one_iff x⁻¹).mpr hinv
    rw [Valuation.map_inv, inv_le_one₀ (W.valuation.pos_iff.mpr (show x ≠ 0 from
      he ▸ V.valuation.pos_iff.mp (by rw [V.valuation_unit]; exact zero_lt_one)))] at hle
    exact hv.not_ge (by simpa [x] using hle)
  · intro a b he
    obtain ⟨u,hu⟩ := (W.valuation_eq_iff _ _).mp he
    have hab : W.inclusion V hw u.val * b = a := Subtype.ext hu
    rw [← hab, map_mul, map_mul, unit, one_mul]

private theorem transport {V W : ValuationSubring K} (hw : W ≤ V) (a b : K)
    (h : W.valuation a = W.valuation b) : V.valuation a = V.valuation b :=
  le_antisymm (refine_le hw h.le) (refine_le hw h.ge)

/-- The value of the common scaling parameter is not one. Hence a
relation between the unscaled values has equal total degrees on both
sides, and gives a relation between the normalized residues. -/
theorem refine_independent {r : ℕ} (V : ValuationSubring K)
    [CharZero (ResidueField V)] {t : K} (ht : V.valuation t < 1) (ht0 : t ≠ 0)
    (u : Fin r → K) (hu : ∀ i, t * u i ∈ V)
    (h : AlgebraicIndependent ℚ (fun i => residue V (⟨t * u i, hu i⟩ : V))) :
    (∀ i, V.valuation (t * u i) = 1) ∧
    ∃ W : ValuationSubring K, W ≤ V ∧ CharZero (ResidueField W) ∧
      ∀ a b : Fin r → ℕ, (∏ j, W.valuation (u j) ^ a j) =
        (∏ j, W.valuation (u j) ^ b j) → a = b := by
  let y (i : Fin r) : V := ⟨t * u i, hu i⟩
  have hv (i : Fin r) : V.valuation (t * u i) = 1 := by
    exact (V.valuation_eq_one_iff (y i)).mp
      ((residue_ne_zero_iff_isUnit _).mp (h.transcendental i).ne_zero)
  obtain ⟨U,_,hi⟩ := independent_nat_values h
  obtain ⟨W,hw,hW,hcomp⟩ := compose V U
  refine ⟨hv,W,hw,hW,fun a b hab => ?_⟩
  have prodVal (d : Fin r → ℕ) (A : ValuationSubring K) :
      A.valuation (∏ j, y j ^ d j : V) =
        A.valuation t ^ (∑ j, d j) * ∏ j, A.valuation (u j) ^ d j := by
    change A.valuation (V.subtype _) = _
    simp only [map_prod, map_pow]
    have hy (i) : V.subtype (y i) = t * u i := rfl
    simp only [hy, map_mul, mul_pow, prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hprod (d : Fin r → ℕ) :
      V.valuation t ^ (∑ j, d j) * V.valuation (∏ j, u j ^ d j) = 1 := by
    rw [map_prod]
    simp only [map_pow, ← prodVal d V]
    change V.valuation (V.subtype _) = _
    simp only [map_prod, map_pow]
    have hy (i) : V.valuation (V.subtype (y i)) = 1 := hv i
    simp only [hy, one_pow, prod_const_one]
  have hco := transport hw (∏ j, u j ^ a j) (∏ j, u j ^ b j) (by
    simpa only [map_prod, map_pow] using hab)
  have he := hprod a
  rw [hco] at he
  have hne := right_ne_zero_of_mul_eq_one (hprod b)
  have heq := mul_right_cancel₀ hne (he.trans (hprod b).symm)
  have hd := (pow_right_strictAnti₀ (V.valuation.pos_iff.mpr ht0) ht).injective heq
  have hred := hcomp (∏ j, y j ^ a j) (∏ j, y j ^ b j) (by rw [prodVal,prodVal,hd,hab])
  apply hi
  simpa only [map_prod, map_pow] using hred

end A36.Flags
