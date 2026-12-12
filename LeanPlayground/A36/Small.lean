module

public import LeanPlayground.A36.Fourier
public import LeanPlayground.A36.Spectrum
public import Mathlib.Algebra.BigOperators.Fin

/-! # Exact positive examples for the two small cycles -/

@[expose] public section

namespace A36

open scoped Real

/-- At time `2π/9` the ratio of the two distinct phases is a primitive cube root. -/
theorem uniform_three : Uniform (phase (n := 3) (2 * π / 9)) := by
  let z := phase (n := 3) (2 * π / 9)
  have hsum : 1 + character (1 : ZMod 3) + character (-1 : ZMod 3) = 0 := by
    have h := (Fin.sum_univ_three (fun k : ZMod 3 => character (k * 1))).symm.trans
      (sum_character (1 : ZMod 3))
    rw [ite_eq_right (by decide : (1 : ZMod 3) ≠ 0)] at h
    change character (0 : ZMod 3) + character (1 : ZMod 3) + character (2 : ZMod 3) = 0 at h
    rwa [AddChar.map_zero_eq_one, show (2 : ZMod 3) = -1 by decide] at h
  have hev : eigenvalue (1 : ZMod 3) = -1 := by
    apply Complex.ofReal_injective
    rw [eigenvalue_eq, Complex.ofReal_neg, Complex.ofReal_one]
    rw [add_assoc] at hsum
    exact eq_neg_of_add_eq_zero_right hsum
  have hr : z 0 / z 1 = character (1 : ZMod 3) := by
    unfold z phase
    rw [hev, show eigenvalue (0 : ZMod 3) = 2 by simp [eigenvalue], ← Complex.exp_sub,
      character_apply, show (1 : ZMod 3).val = 1 by decide]
    push_cast
    congr 1
    ring
  have hi : z 1 / z 0 = character (-1 : ZMod 3) := by
    rw [AddChar.map_neg_eq_inv, ← hr, inv_div]
  have he : z 2 = z 1 := by rw [show (2 : ZMod 3) = -1 by decide]; exact phase_neg _ _
  have hz : z 1 ≠ 0 := phase_ne_zero _ _
  apply (uniform_iff (norm_phase _)).mpr
  intro r h
  refine (Fin.sum_univ_three (fun j : ZMod 3 => z (j + r) / z j)).trans ?_
  rcases (show ∀ i : ZMod 3, i ≠ 0 → i = 1 ∨ i = 2 by decide) r h with rfl | rfl
  · change z 1 / z 0 + z 2 / z 1 + z 0 / z 2 = 0
    rw [he, hi, hr, div_self hz]
    refine Eq.trans ?_ hsum
    ac_rfl
  · change z 2 / z 0 + z 0 / z 1 + z 1 / z 2 = 0
    rw [he, hi, hr, div_self hz]
    refine Eq.trans ?_ hsum
    ac_rfl

/-- The square has phases `i, 1, -i, 1` at time `π/4`. -/
theorem uniform_four : Uniform (phase (n := 4) (π / 4)) := by
  let z := phase (n := 4) (π / 4)
  have h0 : z 0 = Complex.I := by
    unfold z phase
    rw [show eigenvalue (0 : ZMod 4) = 2 by simp [eigenvalue],
      show π / 4 * 2 = π / 2 by ring]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have h1 : z 1 = 1 := by
    have he : eigenvalue (1 : ZMod 4) = 0 := by
      rw [eigenvalue, show (1 : ZMod 4).val = 1 by decide]
      push_cast
      rw [show 2 * π * 1 / 4 = π / 2 by ring, Real.cos_pi_div_two, mul_zero]
    simp [z, phase, he]
  have h2 : z 2 = -Complex.I := by
    have hp : z 0 * z 2 = 1 := by
      simpa [Finset.prod_range_succ, z] using
        phase_prod (π / 4) 0 (2 : ZMod 4) 2 (by decide) (by decide)
    rw [h0] at hp
    exact (mul_left_cancel₀ Complex.I_ne_zero (hp.trans (by simp [Complex.I_mul_I])))
  have h3 : z 3 = 1 := by
    rw [show (3 : ZMod 4) = -1 by decide]
    exact (phase_neg _ _).trans h1
  apply (uniform_iff (norm_phase _)).mpr
  intro r h
  refine (Fin.sum_univ_four (fun j : ZMod 4 => z (j + r) / z j)).trans ?_
  rcases (show ∀ i : ZMod 4, i ≠ 0 → i = 1 ∨ i = 2 ∨ i = 3 by decide) r h with rfl | rfl | rfl
  · change z 1 / z 0 + z 2 / z 1 + z 3 / z 2 + z 0 / z 3 = 0
    rw [h0, h1, h2, h3]
    simp only [div_neg, div_one]
    ring
  · change z 2 / z 0 + z 3 / z 1 + z 0 / z 2 + z 1 / z 3 = 0
    rw [h0, h1, h2, h3, neg_div, div_neg, div_self Complex.I_ne_zero]
    norm_num
  · change z 3 / z 0 + z 0 / z 1 + z 1 / z 2 + z 2 / z 3 = 0
    rw [h0, h1, h2, h3]
    simp only [div_neg, div_one]
    ring

end A36
