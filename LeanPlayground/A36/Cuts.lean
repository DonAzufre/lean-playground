module

public import LeanPlayground.A36.ZeroRatio
public import LeanPlayground.A36.ThreePrime.Leading

/-! # Fourier support restrictions at every valuation threshold

An additive projection onto a closed valuation ball, averaged over the
roots of unity, commutes with the transform. Subtracting the projection
from a multiple of the identity retains exactly the entries outside the ball.
-/

@[expose] public section

namespace A36

open ThreePrime IsLocalRing Finset

variable {n : ℕ} [NeZero n]

/-- Each strict upper level set, for either the original phases or their
reciprocals, is realized by a complex vector of unchanged Fourier weight. -/
theorem fourier_cut (V : ValuationSubring ℂ) [CharZero (ResidueField V)]
    (z : ZMod n → ℂ) (hz : ∀ j, ‖z j‖ = 1) (hs : ∀ j, z (-j) = z j)
    (hu : Uniform z) (x : ℂ) :
    ∃ g : ZMod n → ℂ, (∀ j, g (-j) = g j) ∧ weight g = weight (transform g) ∧
      (∀ j, g j ≠ 0 ↔ V.valuation x < V.valuation (z j)) ∧
      (∀ j, transform g j ≠ 0 ↔ V.valuation x < V.valuation (transform z j)) := by
  classical
  obtain ⟨c, L, hc, hle, he, hmul⟩ := Balance.ball_average V x n (NeZero.pos n)
  have hc1 : V.valuation (c : ℂ) = 1 := by
    have hu' : IsUnit (c : V) := by
      rw [← residue_ne_zero_iff_isUnit, map_natCast]
      exact Nat.cast_ne_zero.mpr hc
    have hcast : ((c : V) : ℂ) = (c : ℂ) := map_natCast V.subtype c
    rw [← hcast]
    exact (V.valuation_eq_one_iff _).mp hu'
  let R : ℂ →+ ℂ :=
    { toFun := fun a => (c : ℂ) * a - L a
      map_zero' := by simp
      map_add' := fun a b => by simp only [mul_add, map_add]; abel }
  have hR (y : ℂ) : R y ≠ 0 ↔ V.valuation x < V.valuation y := by
    change (c : ℂ) * y - L y ≠ 0 ↔ _
    rw [sub_ne_zero]
    constructor
    · exact fun h => lt_of_not_ge (fun h' => h (he y h').symm)
    · intro hy heq
      have h := hle y
      rw [← heq, map_mul, hc1, one_mul] at h
      exact hy.not_ge h
  let g := fun j => R (z j)
  have hT (i : ZMod n) : transform g i = R (transform z i) := by
    unfold transform
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_comm (z j)]
    change ((c : ℂ) * z j - L (z j)) * character (i*j) =
      (c : ℂ) * (character (i*j) * z j) - L (character (i*j) * z j)
    rw [hmul _ (char_power _)]; ring
  refine ⟨g, fun j => congrArg R (hs j), ?_, fun j => hR _, fun j => by rw [hT, hR]⟩
  obtain ⟨hw, hpair⟩ := pairing z hz hu
  have hzn (j) : z j ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have h := Balance.allLevels V z hzn (fun i j => character (i*j))
    n (NeZero.pos n) (fun _ _ => char_power _) hw hpair x
  simp only [weight, g, show ∀ i, transform (fun j => R (z j)) i = R (transform z i) from hT,
    hR, ← not_le]
  have hs₁ := card_filter_add_card_filter_not (s := univ)
    (fun i => V.valuation (z i) ≤ V.valuation x)
  have hs₂ := card_filter_add_card_filter_not (s := univ)
    (fun i => V.valuation (transform z i) ≤ V.valuation x)
  simp only [transform, mul_comm (z _)] at hs₂ ⊢
  omega

end A36
