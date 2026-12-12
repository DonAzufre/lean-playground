module

public import LeanPlayground.A36.Cubic.Projection
public import LeanPlayground.A36.Ramanujan.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diagonal sums on complete height layers

On a constant layer the projection has identical rows and columns.
A row estimate for the primitive Fourier kernel bounds the sum of the
diagonal entries in that layer. Truncating the error separately at
each row controls both the absolute sum and the square sum.
-/

@[expose] public noncomputable section

namespace A36.Cubic

open Finset ThreePrime Ramanujan

variable {n r : ℕ} [NeZero n]

/-- Error assigned to a single row when two reflected columns are paired. -/
def deviation (i : ZMod n) : ℝ := min (1/4) (16*|ρ i|)

theorem deviation_nonneg (i : ZMod n) : 0 ≤ deviation i := by
  unfold deviation
  positivity

theorem deviation_sum :
    ∑ i : ZMod n, deviation i ≤ 16*(2 : ℝ)^n.primeFactors.card := by
  rw [← sum_abs_rho n, mul_sum]
  exact sum_le_sum fun _ _ => min_le_right _ _

theorem deviation_sq :
    ∑ i : ZMod n, deviation i ^ 2 ≤ 4*(2 : ℝ)^n.primeFactors.card := by
  have h (i : ZMod n) : deviation i ^ 2 ≤ 1/4 * deviation i := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (deviation_nonneg i)
  have hs := sum_le_sum (s := univ) fun i _ => h i
  rw [← mul_sum] at hs
  linarith only [hs, deviation_sum (n := n)]

private theorem row_bound (ho : Odd n) (B : Finset (ZMod n))
    (he : ∀ i, -i ∈ B ↔ i ∈ B) (i : ZMod n) :
    ∑ j ∈ B, ρ (i-j) ≤ 7/8 + (B.card : ℝ)/16 + (B.card : ℝ)*deviation i/4 := by
  unfold deviation
  rcases le_total (1/4 : ℝ) (16*|ρ i|) with h | h
  · rw [min_eq_left h]
    linarith only [rho_row_uniform ho B i]
  · rw [min_eq_right h]
    linarith only [rho_row ho B he i]

variable (a : Fin r → EuclideanSpace ℂ (ZMod n))

/-- The primitive projection bound on a layer of equal rows. -/
theorem projection_layer (ho : Odd n) (ha : Orthonormal ℂ a)
    (hu : ∀ l k, ¬ IsUnit k → transform (a l) k = 0) (B : Finset (ZMod n))
    (hb : B.Nonempty) (he : ∀ i, -i ∈ B ↔ i ∈ B)
    (hl : ∀ i ∈ B, ∀ j ∈ B, ∀ l, a l i = a l j) :
    (n : ℝ) * (∑ i ∈ B, projection a i i) ≤
      n.totient * (7/8 + (B.card : ℝ)/16 + (∑ i ∈ B, deviation i)/4) := by
  have hB : (0 : ℝ) < #B := Nat.cast_pos.mpr (card_pos.mpr hb)
  have hs : ∑ i ∈ B, ∑ j ∈ B, projection a i j = (B.card : ℝ) * ∑ i ∈ B, projection a i i := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun j hj => by simp only [projection, hl j hj i hi]
  have hp := projection_primitive a ha hu B
  rw [hs] at hp
  have hr := sum_le_sum (s := B) fun i _ => row_bound ho B he i
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div, ← mul_sum] at hr
  apply le_of_mul_le_mul_left _ hB
  rw [mul_left_comm]
  refine hp.trans ((mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)).trans ?_)
  exact le_of_eq (by ring)

/-- Sum the diagonal estimate over the distinct levels in a reflected set. -/
theorem projection_partition (ho : Odd n) (x : ZMod n → ℝ) (he : ∀ i, x (-i) = x i)
    (ha : Orthonormal ℂ a) (hu : ∀ l k, ¬ IsUnit k → transform (a l) k = 0)
    (hl : ∀ i j, x i = x j → ∀ l, a l i = a l j) (A : Finset (ZMod n))
    (hA : ∀ i, -i ∈ A ↔ i ∈ A) :
    (n : ℝ) * (∑ i ∈ A, projection a i i) ≤
      n.totient * (7/8 * (#(A.image x) : ℝ) + (A.card : ℝ)/16 + (∑ i ∈ A, deviation i)/4) := by
  classical
  have hmap (i) (hi : i ∈ A) : x i ∈ A.image x := mem_image_of_mem x hi
  let B (y : ℝ) := A.filter fun i => x i = y
  have hcard : ∑ y ∈ A.image x, ((B y).card : ℝ) = A.card := by
    simpa [B] using sum_fiberwise_of_maps_to hmap (fun _ => (1 : ℝ))
  have hrow (y : ℝ) (hy : y ∈ A.image x) :
      (n : ℝ) * (∑ i ∈ B y, projection a i i) ≤
        n.totient * (7/8 + ((B y).card : ℝ)/16 + (∑ i ∈ B y, deviation i)/4) := by
    refine projection_layer a ho ha hu (B y) ?_ ?_ ?_
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      exact ⟨i, mem_filter.mpr ⟨hi, rfl⟩⟩
    · intro i
      simp only [B, mem_filter, hA, he]
    · intro i hi j hj
      exact hl i j ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have hs := sum_le_sum hrow
  rw [← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    ← sum_div, hcard, ← sum_div, mul_comm (#(A.image x) : ℝ)] at hs
  simpa only [B, sum_fiberwise_of_maps_to hmap] using hs

/-- Global rank bound in terms of the total number of distinct heights. -/
theorem projection_layers (ho : Odd n) (x : ZMod n → ℝ) (he : ∀ i, x (-i) = x i)
    (a : Fin r → EuclideanSpace ℂ (ZMod n)) (ha : Orthonormal ℂ a)
    (hu : ∀ l k, ¬ IsUnit k → transform (a l) k = 0)
    (hl : ∀ i j, x i = x j → ∀ l, a l i = a l j) :
    (n : ℝ)*r ≤ n.totient * (7/8 * (#(univ.image x) : ℝ) + (n : ℝ)/16 +
      4*(2 : ℝ)^n.primeFactors.card) := by
  have h := projection_partition a ho x he ha hu hl univ (by simp)
  rw [projection_trace _ ha, card_univ, ZMod.card] at h
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (Nat.cast_nonneg _))
  linarith only [deviation_sum (n := n)]

end A36.Cubic
