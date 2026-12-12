module

public import LeanPlayground.A36.ThreePrime.Fourier
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A quadratic trace inequality for simultaneous supports

Restrict the Fourier projection kernel to the prescribed spatial set
and subtract a scalar on the diagonal. The resulting operator acts by
a known scalar on the supported subspace. Applying Bessel's inequality
to its rows bounds that subspace's dimension without any symmetry
assumption on the vectors.
-/

@[expose] public noncomputable section

namespace A36.Flags

open Finset Module ThreePrime
open scoped InnerProductSpace ComplexConjugate

variable {n : ℕ} [NeZero n]

private abbrev PlainSpace (n : ℕ) := EuclideanSpace ℂ (ZMod n)

private def joint (S T : Finset (ZMod n)) : Submodule ℂ (PlainSpace n) where
  carrier := {v | (∀ x, x ∉ S → v x = 0) ∧ (∀ y, y ∉ T → transform v y = 0)}
  zero_mem' := by simp [transform]
  add_mem' := by
    rintro v w ⟨hs,ht⟩ ⟨hs',ht'⟩
    refine ⟨fun x hx => by simp [hs x hx, hs' x hx], ?_⟩
    intro y hy
    simp only [transform, PiLp.add_apply, add_mul, sum_add_distrib]
    exact (congrArg₂ (· + ·) (ht y hy) (ht' y hy)).trans (add_zero _)
  smul_mem' := by
    rintro c v ⟨hs,ht⟩
    refine ⟨fun x hx => by simp [hs x hx], ?_⟩
    intro y hy
    simp only [transform, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
    exact (congrArg (c * ·) (ht y hy)).trans (mul_zero _)

private theorem reproduce (T : Finset (ZMod n)) (x : ZMod n)
    (v : PlainSpace n) (ht : ∀ k, k ∉ T → transform v k = 0) :
    ∑ y, v y * conj (∑ k ∈ T, character (k*(x-y))) = (n : ℂ) * v x := by
  let δ := fun y : ZMod n => if x = y then (1 : ℂ) else 0
  have hδ (k : ZMod n) : transform δ (-k) = character (-(k*x)) := by
    simp [transform, δ, ite_mul, neg_mul]
  calc
    _ = ∑ k ∈ T, transform v k * transform δ (-k) := by
      simp_rw [hδ]
      simp only [transform, map_sum, ← AddChar.map_neg_eq_conj, mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => sum_congr rfl fun y _ => ?_
      rw [mul_assoc, ← AddChar.map_add_eq_mul, mul_sub, neg_sub, sub_eq_add_neg]
    _ = ∑ k, transform v k * transform δ (-k) :=
      sum_subset (subset_univ _) fun k _ hk => by rw [ht k hk, zero_mul]
    _ = _ := by rw [transform_pairing]; simp [δ, mul_ite]

private def rowTest (S T : Finset (ZMod n)) (x : ZMod n) (c : ℝ) : PlainSpace n :=
  WithLp.toLp 2 fun y => if y ∈ S then
    (∑ k ∈ T, character (k*(x-y))) - (if x = y then (c : ℂ) else 0) else 0

private theorem row_inner (S T : Finset (ZMod n)) (x : ZMod n) (c : ℝ)
    (v : PlainSpace n) (hs : ∀ y, y ∉ S → v y = 0)
    (ht : ∀ k, k ∉ T → transform v k = 0) :
    ⟪rowTest S T x c, v⟫_ℂ = (((n : ℝ) - c : ℝ) : ℂ) * v x := by
  rw [PiLp.inner_apply]
  calc
    _ = ∑ y, (v y * conj (∑ k ∈ T, character (k*(x-y))) -
          (if x = y then (c : ℂ) else 0) * v y) := by
      refine sum_congr rfl fun y _ => ?_
      rw [RCLike.inner_apply]
      by_cases hy : y ∈ S
      · simp only [rowTest, WithLp.ofLp_toLp, ite_eq_left hy, map_sub, apply_ite,
          Complex.conj_ofReal, map_zero, mul_sub]
        rw [mul_comm _ (v y)]
        split <;> rfl
      · simp [hs y hy]
    _ = _ := by
      rw [sum_sub_distrib, reproduce T x v ht, Complex.ofReal_sub, Complex.ofReal_natCast, sub_mul]
      simp [ite_mul]

private theorem row_norm (S T : Finset (ZMod n)) (x : ZMod n) (hx : x ∈ S) (c : ℝ) :
    ‖rowTest S T x c‖ ^ 2 = ((T.card : ℝ)-c)^2 +
      ∑ y ∈ S, if x = y then (0 : ℝ) else ‖∑ k ∈ T, character (k*(x-y))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← sum_subset (subset_univ S)]
  · rw [← sum_ite_eq_of_mem S x (fun _ => ((T.card : ℝ)-c)^2) hx, ← sum_add_distrib]
    refine sum_congr rfl fun y hy => ?_
    by_cases he : x = y
    · subst y
      simp [rowTest, hx, ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Real.norm_eq_abs]
    · simp [rowTest, hy, he]
  · intro y _ hy
    simp [rowTest, hy]

private theorem orthogonal_plain {ι : Type} [Fintype ι] (S T : Finset (ZMod n))
    (v : ι → PlainSpace n) (hv : Orthonormal ℂ v)
    (hs : ∀ i x, x ∉ S → v i x = 0) (ht : ∀ i y, y ∉ T → transform (v i) y = 0)
    (c : ℝ) :
    ((n : ℝ) - c)^2 * Fintype.card ι ≤ (S.card : ℝ) * ((T.card : ℝ) - c)^2 +
      ∑ x ∈ S, ∑ y ∈ S, if x = y then (0 : ℝ) else ‖∑ k ∈ T, character (k*(x-y))‖^2 := by
  have hsum (i : ι) : ∑ x ∈ S, ‖v i x‖ ^ 2 = 1 := by
    rw [sum_subset (subset_univ S) (fun x _ hx => by simp [hs i x hx]),
      ← EuclideanSpace.norm_sq_eq, hv.norm_eq_one, one_pow]
  have hr (x : ZMod n) (hx : x ∈ S) :
      ∑ i, ((n : ℝ) - c)^2 * ‖v i x‖ ^ 2 ≤ ((T.card : ℝ)-c)^2 +
        ∑ y ∈ S, if x = y then (0 : ℝ) else ‖∑ k ∈ T, character (k*(x-y))‖^2 := by
    rw [← row_norm S T x hx]
    refine le_trans (le_of_eq ?_) (hv.sum_inner_products_le (s := univ) (rowTest S T x c))
    refine sum_congr rfl fun i _ => ?_
    rw [norm_inner_symm, row_inner S T x c _ (hs i) (ht i), norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
  have h := sum_le_sum hr
  rw [sum_comm, sum_add_distrib] at h
  rw [mul_comm _ (↑(Fintype.card ι) : ℝ)]
  simpa only [← mul_sum, hsum, sum_const, card_univ, nsmul_eq_mul, mul_one] using h

/-- Subtract an arbitrary real multiple of the identity before taking the
quadratic trace of the unnormalized Fourier kernel. -/
theorem plain {ι : Type} [Fintype ι] (S T : Finset (ZMod n))
    (f : ι → ZMod n → ℂ) (hli : LinearIndependent ℂ f)
    (hs : ∀ i j, j ∉ S → f i j = 0) (ht : ∀ i j, j ∉ T → transform (f i) j = 0)
    (c : ℝ) :
    ((n : ℝ) - c)^2 * Fintype.card ι ≤ (S.card : ℝ) * ((T.card : ℝ) - c)^2 +
      ∑ x ∈ S, ∑ y ∈ S, if x = y then (0 : ℝ) else ‖∑ k ∈ T, character (k*(x-y))‖^2 := by
  let V := joint S T
  let g : ι → V := fun i => ⟨WithLp.toLp 2 (f i), hs i, ht i⟩
  have hg : LinearIndependent ℂ g :=
    LinearIndependent.of_comp ((WithLp.linearEquiv 2 ℂ _).toLinearMap.comp V.subtype) hli
  let b := stdOrthonormalBasis ℂ V
  have hb := b.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  have h := orthogonal_plain S T _ hb (fun i => (b i).property.1) (fun i => (b i).property.2) c
  rw [Fintype.card_fin] at h
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hg.fintype_card_le_finrank)
    (sq_nonneg _)).trans h

end A36.Flags
