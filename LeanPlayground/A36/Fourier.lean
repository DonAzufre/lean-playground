module

public import LeanPlayground.A36.Character
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Fourier criterion for exact uniform mixing on a cycle

The proof uses only unit modulus of the spectral phases. In particular it applies
to candidate vectors independently of whether a physical time realizes them.
-/

@[expose] public section

namespace A36

open scoped ComplexConjugate

variable {n : ℕ} [NeZero n]

/-- State amplitude for the positive-sign inverse discrete Fourier transform. -/
noncomputable def amplitude (z : ZMod n → ℂ) (j : ZMod n) : ℂ :=
  (∑ k, z k * character (j * k)) / (n : ℂ)

/-- Every site has the same probability, exactly `1/n`. -/
def Uniform (z : ZMod n → ℂ) : Prop :=
  ∀ j, ‖amplitude z j‖ ^ 2 = 1 / (n : ℝ)

/-- Cyclic autocorrelation in ratio form, appropriate for unit phases. -/
noncomputable def correlation (z : ZMod n → ℂ) (r : ZMod n) : ℂ :=
  ∑ k, z (k + r) / z k

variable {z : ZMod n → ℂ}

theorem correlation_zero (hz : ∀ k, ‖z k‖ = 1) : correlation z 0 = n := by
  have hnz (k : ZMod n) : z k ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  simp [correlation, div_self, hnz, ZMod.card]

/-- Expand the squared Fourier sum and reindex the two frequencies by their difference. -/
theorem probability_eq_sum (hz : ∀ k, ‖z k‖ = 1) (j : ZMod n) :
    ((‖amplitude z j‖ ^ 2 : ℝ) : ℂ) =
      (∑ r, correlation z r * character (j * r)) / (n : ℂ) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, amplitude, map_div₀, map_natCast,
    div_mul_div_comm, sq]
  congr 1
  rw [map_sum, Finset.mul_sum]
  simp only [correlation, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun r k => z (k + r) / z k * character (j * r))]
  refine Finset.sum_congr rfl fun k _ => ?_
  symm
  refine Fintype.sum_equiv (Equiv.addLeft k) _ _ fun r => ?_
  change z (k + r) / z k * character (j * r) =
      z (k + r) * character (j * (k + r)) * conj (z k * character (j * k))
  rw [map_mul (starRingEnd ℂ), ← RCLike.inv_eq_conj (hz k), ← AddChar.map_neg_eq_conj, div_eq_mul_inv,
    mul_mul_mul_comm (z (k + r)) (character _), ← AddChar.map_add_eq_mul, mul_add,
    add_comm (j * k), add_neg_cancel_right]

/-- Flat probabilities are equivalent to exact cancellation at every nonzero shift. -/
theorem uniform_iff (hz : ∀ k, ‖z k‖ = 1) :
    Uniform z ↔ ∀ r, r ≠ 0 → correlation z r = 0 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have flat : Uniform z ↔ ∀ j, (∑ r, correlation z r * character (j * r)) = n := by
    refine forall_congr' fun j => ?_
    rw [← Complex.ofReal_inj, probability_eq_sum hz j, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_natCast, div_eq_iff (pow_ne_zero _ hn), sq,
      ← mul_assoc, one_div, inv_mul_cancel₀ hn, one_mul]
  rw [flat]
  constructor
  · intro h r hr
    -- Project onto the frequency r. Orthogonality leaves just n times its coefficient.
    have hs : (∑ j : ZMod n, (∑ s, correlation z s * character (j * s)) *
        character (j * -r)) = 0 := by
      simp_rw [h]
      rw [← Finset.mul_sum, sum_character, ite_eq_right (neg_ne_zero.mpr hr), mul_zero]
    simp_rw [Finset.sum_mul, mul_assoc, ← AddChar.map_add_eq_mul, ← mul_add] at hs
    rw [Finset.sum_comm] at hs
    simp_rw [← Finset.mul_sum, sum_character] at hs
    simpa [← sub_eq_add_neg, sub_eq_zero, mul_ite, hn] using hs
  · intro h j
    rw [Finset.sum_eq_single 0]
    · simp [correlation_zero hz]
    · exact fun r _ hr => by rw [h r hr, zero_mul]
    · simp

end A36
