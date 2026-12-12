module

public import LeanPlayground.A36.Fourier

/-! # Fourier duality for a flat phase vector

The transform here has no normalization. The inverse on reciprocal coordinates
therefore uses the negative frequency and a factor of `1/n`. Pairing against
these reciprocal coordinates gives an identity for arbitrary test vectors.
-/

@[expose] public section

namespace A36.ThreePrime

open scoped ComplexConjugate

variable {n : ℕ} [NeZero n]

/-- Positive-sign unnormalized Fourier transform. -/
noncomputable def transform (z : ZMod n → ℂ) (j : ZMod n) : ℂ :=
  ∑ k, z k * character (j * k)

variable {z : ZMod n → ℂ}

theorem transform_even (hs : ∀ k, z (-k) = z k) (j : ZMod n) :
    transform z (-j) = transform z j := by
  unfold transform
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun k => ?_
  rw [Equiv.neg_apply, hs, mul_neg, neg_mul]

/-- A flat vector gives two reciprocal Fourier transforms, with product `n`. -/
theorem transform_mul_inverse (hz : ∀ k, ‖z k‖ = 1) (hu : Uniform z) (j : ZMod n) :
    transform z j * transform (fun k => (z k)⁻¹) (-j) = n := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h := congrArg Complex.ofReal (hu j)
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, amplitude, map_div₀, map_natCast,
    div_mul_div_comm, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
    div_eq_iff (mul_ne_zero hn hn), ← mul_assoc, one_div, inv_mul_cancel₀ hn, one_mul,
    map_sum] at h
  unfold transform
  simpa only [map_mul (starRingEnd ℂ), ← RCLike.inv_eq_conj (hz _),
    ← AddChar.map_neg_eq_conj, neg_mul] using h

theorem transform_ne_zero (hz : ∀ k, ‖z k‖ = 1) (hu : Uniform z) (j : ZMod n) :
    transform z j ≠ 0 := by
  intro h
  have hw := transform_mul_inverse hz hu j
  rw [h, zero_mul] at hw
  exact (Nat.cast_ne_zero.mpr (NeZero.ne n)) hw.symm

theorem inverse_transform (hz : ∀ k, ‖z k‖ = 1) (hu : Uniform z) (j : ZMod n) :
    (transform z j)⁻¹ = transform (fun k => (z k)⁻¹) (-j) / n := by
  apply inv_eq_of_mul_eq_one_right
  rw [← mul_div_assoc, transform_mul_inverse hz hu, div_self (Nat.cast_ne_zero.mpr (NeZero.ne n))]

/-- Orthogonality without complex conjugation, using a reflected second factor. -/
theorem transform_pairing (u v : ZMod n → ℂ) :
    ∑ j, transform u j * transform v (-j) = (n : ℂ) * ∑ k, u k * v k := by
  simp_rw [transform, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  have h (i j : ZMod n) : j * k + -j * i = j * (k - i) := by ring
  simp_rw [mul_mul_mul_comm (u k) (character _), ← AddChar.map_add_eq_mul, h,
    ← Finset.mul_sum, sum_character]
  simp [sub_eq_zero, mul_ite, mul_comm]

/-- The test vector and its transform have equal sums relative to `z` and its transform. -/
theorem ratio_pairing (hz : ∀ k, ‖z k‖ = 1) (hu : Uniform z) (u : ZMod n → ℂ) :
    ∑ k, u k / z k = ∑ j, transform u j / transform z j := by
  simp_rw [div_eq_mul_inv, inverse_transform hz hu, div_eq_mul_inv, ← mul_assoc]
  rw [← Finset.sum_mul, transform_pairing, ← div_eq_mul_inv,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]

/-- Pairing in matrix form, with the Fourier kernel on the left. -/
theorem pairing (z : ZMod n → ℂ) (hz : ∀ j, ‖z j‖ = 1) (hu : Uniform z) :
    (∀ i : ZMod n, (∑ j, character (i * j) * z j) ≠ 0) ∧
      ∀ v : ZMod n → ℂ, ∑ i, v i / z i =
        ∑ i, (∑ j, character (i * j) * v j) / (∑ j, character (i * j) * z j) := by
  constructor
  · simpa only [transform, mul_comm (z _)] using transform_ne_zero hz hu
  · intro v
    simpa only [transform, mul_comm (z _), mul_comm (v _)] using ratio_pairing hz hu v

/-- Reversing the phases reflects the autocorrelation shifts. -/
theorem uniform_inv (z : ZMod n → ℂ) (hz : ∀ j, ‖z j‖ = 1) (hu : Uniform z) :
    Uniform (fun j => (z j)⁻¹) := by
  apply (uniform_iff (fun j => by simp [hz])).mpr
  intro r hr
  rw [← (uniform_iff hz).mp hu (-r) (neg_ne_zero.mpr hr)]
  unfold correlation
  refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun k => ?_
  change (z (k + r))⁻¹ / (z k)⁻¹ = z (k + r + -r) / z (k + r)
  rw [add_neg_cancel_right, inv_div_inv]

end A36.ThreePrime
