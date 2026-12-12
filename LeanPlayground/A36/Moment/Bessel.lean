module

public import LeanPlayground.A36.Moment.Kernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The quadratic trace on the even subspace

Test the sum of a row and its reflection against the orthonormal basis
of the joint support space. The row includes a scalar diagonal shift.
-/

@[expose] public noncomputable section

namespace A36.Moment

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

private theorem reproduce (T : Finset (ZMod n)) (x : ZMod n)
    (v : Space n) (ht : ∀ k, k ∉ T → transform v k = 0) :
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

/-- A shifted Fourier kernel evaluated on a difference. -/
def row (T : Finset (ZMod n)) (c b : ℝ) (h : ZMod n) :=
  (if h = 0 then c else 0) + b * coeff T h

private theorem apply_row {T : Finset (ZMod n)} (hT : ∀ i, -i ∈ T ↔ i ∈ T)
    (c b : ℝ) (x : ZMod n) (v : Space n) (ht : ∀ k, k ∉ T → transform v k = 0) :
    ∑ y, v y * (row T c b (x-y) : ℂ) = ((c+b*n:ℝ):ℂ) * v x := by
  have hc (h : ZMod n) : (coeff T h : ℂ) = conj (∑ k ∈ T, character (k*h)) := by
    rw [← cast_coeff hT, Complex.conj_ofReal]
  simp only [row, sub_eq_zero, Complex.ofReal_add, Complex.ofReal_mul, apply_ite
    Complex.ofReal, Complex.ofReal_zero, hc, mul_add, mul_ite, mul_zero, sum_add_distrib,
    sum_ite_eq, mem_univ, ↓reduceIte]
  simp_rw [mul_left_comm (v _) (b:ℂ), ← mul_sum]
  rw [reproduce T x v ht, Complex.ofReal_natCast]
  ring

private def test (S T : Finset (ZMod n)) (c b : ℝ) (x : ZMod n) : Space n :=
  WithLp.toLp 2 fun y => if y ∈ S then ((row T c b (x-y) + row T c b (x+y) : ℝ):ℂ) else 0

private theorem inner_test (S : Finset (ZMod n)) {T : Finset (ZMod n)}
    (hT : ∀ i, -i ∈ T ↔ i ∈ T) (c b : ℝ) (x : ZMod n)
    (v : Space n) (he : ∀ y, v (-y) = v y) (hs : ∀ y, y ∉ S → v y = 0)
    (ht : ∀ k, k ∉ T → transform v k = 0) :
    ⟪test S T c b x, v⟫_ℂ = ((2*(c+b*n):ℝ):ℂ) * v x := by
  have inv : (∑ y, v y * (row T c b (x+y):ℂ)) = ∑ y, v y * (row T c b (x-y):ℂ) := by
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun y => ?_
    rw [Equiv.neg_apply, he, sub_neg_eq_add]
  rw [PiLp.inner_apply, two_mul, Complex.ofReal_add, add_mul, ← apply_row hT c b x v ht]
  conv_rhs => rhs; rw [← inv]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [RCLike.inner_apply]
  by_cases hy : y ∈ S
  · simp [test, hy, mul_add]
  · simp [hs y hy]

private theorem norm_test (S T : Finset (ZMod n)) (c b : ℝ) (x : ZMod n) :
    ‖test S T c b x‖^2 = ∑ y ∈ S, (row T c b (x-y)+row T c b (x+y))^2 := by
  rw [EuclideanSpace.norm_sq_eq, ← sum_subset (subset_univ S)]
  · exact sum_congr rfl fun y hy => by simp [test, hy, -Complex.ofReal_add, Real.norm_eq_abs]
  · intro y _ hy
    simp [test, hy]

private theorem orthogonal {ι : Type} [Fintype ι] (S : Finset (ZMod n))
    {T : Finset (ZMod n)} (hT : ∀ i, -i ∈ T ↔ i ∈ T)
    (v : ι → Space n) (hv : Orthonormal ℂ v) (he : ∀ i j, v i (-j) = v i j)
    (hs : ∀ i x, x ∉ S → v i x = 0) (ht : ∀ i y, y ∉ T → transform (v i) y = 0)
    (c b : ℝ) :
    (2*(c+b*n))^2 * Fintype.card ι ≤
      ∑ x ∈ S, ∑ y ∈ S, (row T c b (x-y)+row T c b (x+y))^2 := by
  have hsum (i : ι) : ∑ x ∈ S, ‖v i x‖ ^ 2 = 1 := by
    rw [sum_subset (subset_univ S) (fun x _ hx => by simp [hs i x hx]),
      ← EuclideanSpace.norm_sq_eq, hv.norm_eq_one, one_pow]
  have hr (x : ZMod n) :
      ∑ i, (2*(c+b*n))^2 * ‖v i x‖ ^ 2 ≤
        ∑ y ∈ S, (row T c b (x-y)+row T c b (x+y))^2 := by
    rw [← norm_test S T c b x]
    refine le_trans (le_of_eq ?_) (hv.sum_inner_products_le (s := univ) (test S T c b x))
    refine sum_congr rfl fun i _ => ?_
    rw [norm_inner_symm, inner_test S hT c b x _ (he i) (hs i) (ht i),
      norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow |2*(c+b*n)|, sq_abs]
  have h := sum_le_sum (s := S) fun x _ => hr x
  rw [sum_comm] at h
  rw [mul_comm _ (↑(Fintype.card ι) : ℝ)]
  simpa only [← mul_sum, hsum, sum_const, card_univ, nsmul_eq_mul, mul_one] using h

theorem bessel {ι : Type} [Fintype ι] (S T : Finset (ZMod n))
    (hT : ∀ i, -i ∈ T ↔ i ∈ T)
    (f : ι → ZMod n → ℂ) (hli : LinearIndependent ℂ f)
    (he : ∀ i j, f i (-j) = f i j)
    (hs : ∀ i j, f i j ≠ 0 → j ∈ S) (ht : ∀ i j, transform (f i) j ≠ 0 → j ∈ T)
    (c b : ℝ) :
    (2*(c+b*n))^2 * Fintype.card ι ≤
      ∑ x ∈ S, ∑ y ∈ S, (row T c b (x-y)+row T c b (x+y))^2 := by
  let V := supported S T
  let g : ι → V := fun i => ⟨WithLp.toLp 2 (f i), he i,
    fun j hj => not_ne_iff.mp (mt (hs i j) hj), fun j hj => not_ne_iff.mp (mt (ht i j) hj)⟩
  have hg : LinearIndependent ℂ g :=
    LinearIndependent.of_comp ((WithLp.linearEquiv 2 ℂ _).toLinearMap.comp V.subtype) hli
  let B := stdOrthonormalBasis ℂ V
  have hB := B.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  have h := orthogonal S hT _ hB (fun i => (B i).property.1)
    (fun i => (B i).property.2.1) (fun i => (B i).property.2.2) c b
  rw [Fintype.card_fin] at h
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hg.fintype_card_le_finrank)
    (sq_nonneg _)).trans h

end A36.Moment
