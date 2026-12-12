module

public import LeanPlayground.A36.ThreePrime.Fourier
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trace bound for even vectors with two prescribed supports

The test vector for a frequency is the sum of its character and the
reflected character, restricted to the spatial support. Pairing it with
an even vector doubles the Fourier coefficient. Bessel's inequality bounds
the sum of these squared coefficients over an orthonormal basis, while
Parseval counts each basis vector once after the Fourier normalization.
-/

@[expose] public noncomputable section

namespace A36.Flags

open Finset Module ThreePrime
open scoped InnerProductSpace ComplexConjugate

variable {n : ℕ} [NeZero n]

private abbrev Space (n : ℕ) := EuclideanSpace ℂ (ZMod n)

private def supported (s t : Finset (ZMod n)) : Submodule ℂ (Space n) where
  carrier := {v | (∀ x, v (-x) = v x) ∧ (∀ x, x ∉ s → v x = 0) ∧
    (∀ y, y ∉ t → transform v y = 0)}
  zero_mem' := by simp [transform]
  add_mem' := by
    rintro v w ⟨hv, hs, ht⟩ ⟨hw, hs', ht'⟩
    refine ⟨fun x => by simp [hv, hw], fun x hx => by simp [hs x hx, hs' x hx], ?_⟩
    intro y hy
    simp only [transform, PiLp.add_apply, add_mul, sum_add_distrib]
    exact (congrArg₂ (· + ·) (ht y hy) (ht' y hy)).trans (add_zero _)
  smul_mem' := by
    rintro c v ⟨hv, hs, ht⟩
    refine ⟨fun x => by simp [hv], fun x hx => by simp [hs x hx], ?_⟩
    intro y hy
    simp only [transform, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
    exact (congrArg (c * ·) (ht y hy)).trans (mul_zero _)

/-- Parseval for the unnormalized transform on the cycle. -/
theorem parseval (v : EuclideanSpace ℂ (ZMod n)) :
    ∑ y, ‖transform v y‖ ^ 2 = (n : ℝ) * ‖v‖ ^ 2 := by
  have hc (y : ZMod n) : transform (fun x => conj (v x)) (-y) = conj (transform v y) := by
    simp only [transform, neg_mul, AddChar.map_neg_eq_conj, map_sum, map_mul]
  apply Complex.ofReal_injective
  rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_sum, Complex.ofReal_sum]
  simp only [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← hc]
  exact transform_pairing _ _

private def test (s : Finset (ZMod n)) (y : ZMod n) : Space n :=
  WithLp.toLp 2 fun x => if x ∈ s then character (-(y*x)) + character (y*x) else 0

private theorem test_inner (s : Finset (ZMod n)) (y : ZMod n) (v : Space n)
    (he : ∀ x, v (-x) = v x) (hs : ∀ x, x ∉ s → v x = 0) :
    ⟪test s y, v⟫_ℂ = 2 * transform v y := by
  rw [PiLp.inner_apply, two_mul]
  calc
    _ = transform v (-y) + transform v y := by
      rw [transform, transform, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [RCLike.inner_apply]
      by_cases hx : x ∈ s
      · simp only [test, WithLp.ofLp_toLp, ite_eq_left hx, map_add, ← AddChar.map_neg_eq_conj,
          neg_neg, neg_mul, mul_add]
        exact add_comm _ _
      · simp [hs x hx]
    _ = _ := by rw [transform_even he y]

private theorem test_norm (s : Finset (ZMod n)) (y : ZMod n) :
    ‖test s y‖ ^ 2 = ∑ x ∈ s, 2 * (1 + (character (2*x*y)).re) := by
  rw [EuclideanSpace.norm_sq_eq, ← sum_subset (subset_univ s)]
  · refine sum_congr rfl fun x hx => ?_
    simp only [test, WithLp.ofLp_toLp, ite_eq_left hx]
    rw [@norm_add_sq ℂ, RCLike.inner_apply, ← AddChar.map_neg_eq_conj,
      neg_neg, ← AddChar.map_add_eq_mul, AddChar.norm_apply, AddChar.norm_apply,
      RCLike.re_to_complex, show y * x + y * x = 2 * x * y by ring]
    ring
  · intro x _ hx
    simp [test, hx]

private theorem orthonormal_trace {ι : Type} [Fintype ι] (s t : Finset (ZMod n))
    (v : ι → Space n) (hv : Orthonormal ℂ v) (he : ∀ i x, v i (-x) = v i x)
    (hs : ∀ i x, x ∉ s → v i x = 0) (ht : ∀ i y, y ∉ t → transform (v i) y = 0) :
    (2 : ℝ) * n * Fintype.card ι ≤
      (s.card : ℝ) * t.card + ∑ x ∈ s, ∑ y ∈ t, (character (2*x*y)).re := by
  have hsum (i : ι) : ∑ y ∈ t, ‖transform (v i) y‖ ^ 2 = (n : ℝ) := by
    rw [sum_subset (subset_univ t) (fun y _ hy => by simp [ht i y hy]),
      parseval, hv.norm_eq_one, one_pow, mul_one]
  have htest (y : ZMod n) : ∑ i, 4 * ‖transform (v i) y‖ ^ 2 ≤
      ∑ x ∈ s, 2 * (1 + (character (2*x*y)).re) := by
    rw [← test_norm]
    refine le_trans (le_of_eq ?_) (hv.sum_inner_products_le (s := univ) (test s y))
    refine sum_congr rfl fun i _ => ?_
    rw [norm_inner_symm, test_inner s y _ (he i) (hs i), norm_mul, Complex.norm_two, mul_pow]
    norm_num
  have h := sum_le_sum (s := t) (fun y _ => htest y)
  rw [sum_comm, sum_comm (s := t) (t := s)] at h
  simp only [← mul_sum, hsum, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ,
    mul_one] at h
  linarith

/-- The joint spatial and Fourier supports of an independent family of
even vectors must have at least this much overlap in the even Fourier basis.
Neither prescribed support needs to be closed under reflection. -/
theorem trace_bound {ι : Type} [Fintype ι] (s t : Finset (ZMod n))
    (f : ι → ZMod n → ℂ) (hli : LinearIndependent ℂ f) (he : ∀ i j, f i (-j) = f i j)
    (hs : ∀ i j, j ∉ s → f i j = 0) (ht : ∀ i j, j ∉ t → transform (f i) j = 0) :
    (2 : ℝ) * n * Fintype.card ι ≤
      (s.card : ℝ) * t.card + ∑ x ∈ s, ∑ y ∈ t, (character (2*x*y)).re := by
  let V := supported s t
  let g : ι → V := fun i => ⟨WithLp.toLp 2 (f i), he i, hs i, ht i⟩
  have hg : LinearIndependent ℂ g :=
    LinearIndependent.of_comp ((WithLp.linearEquiv 2 ℂ _).toLinearMap.comp V.subtype) hli
  let b := stdOrthonormalBasis ℂ V
  have hb := b.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  have h := orthonormal_trace s t _ hb (fun i => (b i).property.1)
    (fun i => (b i).property.2.1) (fun i => (b i).property.2.2)
  rw [Fintype.card_fin] at h
  exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hg.fintype_card_le_finrank)
    (by positivity)) h

end A36.Flags
