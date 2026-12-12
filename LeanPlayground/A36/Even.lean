module

public import LeanPlayground.A36.Fourier
public import LeanPlayground.A36.Spectrum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Even cycles

Translation by half the cycle in frequency space inverts the phases.
Consequently each amplitude is real or purely imaginary. Uniformity
then forces algebraic amplitudes and hence algebraic phases.
The six-cycle is excluded separately by two correlation equations.
-/

@[expose] public section

namespace A36

open scoped ComplexConjugate

variable {n : ℕ} [NeZero n]

private theorem inverse_fourier (z : ZMod n → ℂ) (k : ZMod n) :
    ∑ j, amplitude z j * character (j * -k) = z k := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  apply mul_right_cancel₀ hn
  rw [Finset.sum_mul]
  simp_rw [amplitude, mul_right_comm _ (character _) (n : ℂ), div_mul_cancel₀ _ hn,
    Finset.sum_mul, mul_assoc, ← AddChar.map_add_eq_mul, ← mul_add]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_character]
  simp [← sub_eq_add_neg, sub_eq_zero, mul_ite]

private theorem phase_pair (t : ℝ) {h : ZMod n} (hne : h ≠ 0)
    (hh : h + h = 0) (k : ZMod n) : phase t k * phase t (k + h) = 1 := by
  have h2 : (↑(2 : ℕ) : ZMod n) * h = 0 := by rw [Nat.cast_ofNat, two_mul, hh]
  simpa [Finset.prod_range_succ] using phase_prod t k h 2 hne h2

private theorem conj_amplitude (t : ℝ) {h : ZMod n} (hne : h ≠ 0)
    (hh : h + h = 0) (j : ZMod n) :
    conj (amplitude (phase t) j) = amplitude (phase t) j * character (j * h) := by
  rw [amplitude, map_div₀, map_natCast, map_sum, div_mul_eq_mul_div, Finset.sum_mul]
  congr 1
  refine Fintype.sum_equiv ((Equiv.addRight h).trans (Equiv.neg _)) _ _ fun k => ?_
  change conj (phase t k * character (j * k)) =
    phase t (-(k + h)) * character (j * -(k + h)) * character (j * h)
  rw [map_mul, ← AddChar.map_neg_eq_conj, ← RCLike.inv_eq_conj (norm_phase t k),
    (mul_eq_one_iff_inv_eq₀ (phase_ne_zero t k)).mp (phase_pair t hne hh k),
    phase_neg, mul_assoc, ← AddChar.map_add_eq_mul, ← mul_add, neg_add,
    add_assoc, neg_add_cancel, add_zero, mul_neg]

private theorem amplitude_fourth (he : Even n) (t : ℝ) (hu : Uniform (phase (n := n) t))
    (j : ZMod n) : amplitude (phase t) j ^ 4 = (1 / (n : ℂ)) ^ 2 := by
  obtain ⟨m, hm⟩ := he
  have hn := NeZero.ne n
  have hne : (m : ZMod n) ≠ 0 := by
    intro h
    have heq := ZMod.val_natCast_of_lt (show m < n by omega)
    rw [h, ZMod.val_zero] at heq
    omega
  have hh : (m : ZMod n) + m = 0 := by rw [← Nat.cast_add, ← hm, ZMod.natCast_self]
  have hs : character (j * (m : ZMod n)) ^ 2 = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, two_nsmul, ← mul_add, hh, mul_zero,
      AddChar.map_zero_eq_one]
  have hp : amplitude (phase t) j * conj (amplitude (phase t) j) = 1 / (n : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu j, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_natCast]
  rw [← hp, conj_amplitude t hne hh, mul_pow, mul_pow, hs]
  ring

/-- Flatness on an even cycle makes every spectral phase algebraic.
The fourth powers of the amplitudes are rational, and Fourier inversion
involves only sums and products with roots of unity. -/
theorem even_algebraic (he : Even n) (t : ℝ) (hu : Uniform (phase (n := n) t))
    (k : ZMod n) : IsAlgebraic ℚ (phase t k) := by
  have ha (j : ZMod n) : IsAlgebraic ℚ (amplitude (phase t) j) := by
    apply IsAlgebraic.of_pow (show 0 < 4 by decide)
    rw [amplitude_fourth he t hu]
    have hq : IsAlgebraic ℚ (1 / (n : ℂ)) := by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using
        isAlgebraic_ratCast ℚ (A := ℂ) (1 / (n : ℚ))
    exact hq.pow 2
  have hc (j : ZMod n) : IsAlgebraic ℚ (character j) := by
    apply IsAlgebraic.of_pow (NeZero.pos n)
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
    exact isAlgebraic_one
  rw [← inverse_fourier (phase t) k]
  exact Finset.sum_induction _ (fun x : ℂ => IsAlgebraic ℚ x) (fun _ _ hx hy => hx.add hy)
    isAlgebraic_zero (fun j _ => (ha j).mul (hc _))

/-- With the six phases of the form `x², x, y, y², y, x` and `xy = 1`,
the first two shifts force incompatible polynomials in `c = x + y`. -/
private theorem six_sums {K : Type*} [Field K] [CharZero K] (z : ZMod 6 → K) (hz : ∀ k, z k ≠ 0)
    (hs : ∀ k, z (-k) = z k) (hp : ∀ k, z k * z (k + 3) = 1)
    (he : ∏ j ∈ Finset.range 3, z (0 + (j : ZMod 6) * 2) = 1)
    (hc : ∀ r : ZMod 6, r ≠ 0 → ∑ k, z (k + r) / z k = 0) : False := by
  have shift (r : ZMod 6) (hr : r ≠ 0) :
      ∑ k, z (k + r) * z (k + 3) = 0 := by
    rw [← hc r hr]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_eq_mul_inv, (mul_eq_one_iff_inv_eq₀ (hz k)).mp (hp k)]
  have h4 : z 4 = z 2 := by rw [show (4 : ZMod 6) = -2 by decide, hs]
  have h5 : z 5 = z 1 := by rw [show (5 : ZMod 6) = -1 by decide, hs]
  have hxy : z 1 * z 2 = 1 := by
    simpa only [show (1 + 3 : ZMod 6) = 4 by decide, h4] using hp 1
  have h0 : z 0 = z 1 ^ 2 := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, zero_mul, one_mul, zero_add, show (2 * 2 : ZMod 6) = 4 by decide,
      h4] at he
    apply mul_right_cancel₀ (pow_ne_zero 2 (hz 2))
    rw [← mul_pow, hxy, one_pow, sq, ← mul_assoc]
    exact he
  have h3 : z 3 = z 2 ^ 2 := by
    apply mul_left_cancel₀ (hz 0)
    rw [show z 0 * z 3 = 1 by simpa using hp 0, h0, ← mul_pow, hxy, one_pow]
  have h1 := Fin.sum_univ_six (fun k : ZMod 6 => z (k + 1) * z (k + 3))
  have h2 := Fin.sum_univ_six (fun k : ZMod 6 => z (k + 2) * z (k + 3))
  have shift1 := h1.symm.trans (shift 1 (by decide))
  have shift2 := h2.symm.trans (shift 2 (by decide))
  change z 1 * z 3 + z 2 * z 4 + z 3 * z 5 + z 4 * z 0 +
    z 5 * z 1 + z 0 * z 2 = 0 at shift1
  change z 2 * z 3 + z 3 * z 4 + z 4 * z 5 + z 5 * z 0 +
    z 0 * z 1 + z 1 * z 2 = 0 at shift2
  rw [h4, h5, h0, h3] at shift1 shift2
  let c := z 1 + z 2
  have hquad : c ^ 2 + 2 * c - 2 = 0 := by
    unfold c
    linear_combination shift1 + (2 - 2 * (z 1 + z 2)) * hxy
  have hcubic : c ^ 3 - 3 * c + 1 = 0 := by
    unfold c
    linear_combination shift2 / 2 + (3 * (z 1 + z 2) - 1) * hxy
  have heq : c = 1 := by
    linear_combination (hcubic - (c - 2) * hquad) / 3
  rw [heq] at hquad
  norm_num at hquad

/-- The six-cycle has rational eigenvalues, so it needs a direct argument.
Its correlations at shifts one and two already contradict each other. -/
theorem no_uniform_six (t : ℝ) : ¬ Uniform (phase (n := 6) t) := by
  intro hu
  exact six_sums (phase t) (phase_ne_zero t) (phase_neg t)
    (phase_pair t (h := (3 : ZMod 6)) (by decide) (by decide))
    (phase_prod t 0 (2 : ZMod 6) 3 (by decide) (by decide))
    ((uniform_iff (norm_phase t)).mp hu)

end A36
