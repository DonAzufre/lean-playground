module

public import LeanPlayground.A36.Cubic.Layers
public import LeanPlayground.A36.Cubic.Flags
public import LeanPlayground.A36.Cubic.Coarea
import LeanPlayground.A36.Flags.EvenBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projection estimates on strict prefixes

Equal-sized Fourier flags bound the number of distinct values above or
below a cut. The diagonal bound on its individual height layers therefore
gives a quadratic estimate for the whole cut.
-/

@[expose] public section

namespace A36.Cubic

open Finset ThreePrime

variable {n r : ℕ} [NeZero n]

/-- A strict upper prefix contains at most this many distinct values. -/
theorem Prefix.count {x : ZMod n → ℝ} (hf : Prefix x) (ho : Odd n) (c : ℝ) :
    let A := univ.filter fun i => c < x i
    2*(n : ℝ)*#(A.image x) ≤ (A.card : ℝ)^2 + Real.sqrt n * A.card := by
  intro A
  obtain ⟨T, hT, _, f, hi, he, hs, ht⟩ := hf c
  have h := A36.Flags.even_bound ho A T f hi he hs ht
  change A.card = T.card at hT
  rw [← hT, Fintype.card_coe, ← sq, mul_assoc (n : ℝ), ← sq,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)] at h
  exact h

theorem Outer.count {x : ZMod n → ℝ} {m : ℝ} {A : Finset (ZMod n)}
    (hA : Outer x m A) (ho : Odd n) (hf : Prefix x ∧ Prefix (fun i => -x i)) :
    2*(n : ℝ)*#(A.image x) ≤ (A.card : ℝ)^2 + Real.sqrt n * A.card := by
  rcases hA with ⟨c, _, rfl⟩ | ⟨c, _, rfl⟩
  · exact hf.1.count ho c
  · have h := hf.2.count ho (-c)
    have hc (U : Finset (ZMod n)) : #(U.image fun i => -x i) = #(U.image x) := by
      rw [← card_image_of_injective (U.image x) neg_injective, image_image]
      rfl
    simpa only [neg_lt_neg_iff, hc] using h

theorem Outer.reflected {x : ZMod n → ℝ} {m : ℝ} {A : Finset (ZMod n)}
    (hA : Outer x m A) (he : ∀ i, x (-i) = x i) : ∀ i, -i ∈ A ↔ i ∈ A := by
  rcases hA with ⟨c, _, rfl⟩ | ⟨c, _, rfl⟩ <;> simp [he]

private theorem diagonal_arithmetic {N R F D M L E : ℝ} (hn : 0 < N) (hr : 0 < R)
    (hF : F ≤ 4*R) (hm : 0 ≤ M) (hl : 0 ≤ L) (he : 0 ≤ E)
    (hp : N*D ≤ F * (7/8*L + M/16 + E/4))
    (hc : 2*N*L ≤ M^2 + Real.sqrt N * M) :
    N/R*D ≤ (1/4+7/4*(M/N)+7/(4*Real.sqrt N))*M + E := by
  have h₁ : N * (M/N) = M := mul_div_cancel₀ _ hn.ne'
  have h₂ : N * (7/(4*Real.sqrt N)) = 7/4 * Real.sqrt N := by
    have hs := Real.sqrt_pos.mpr hn
    field_simp
    rw [Real.sq_sqrt hn.le]
  have hL : 7/2*L ≤ (7/4*(M/N)+7/(4*Real.sqrt N))*M := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [hc, congrArg (fun t => t*M) h₁, congrArg (fun t => t*M) h₂]
  have h := hp.trans (mul_le_mul_of_nonneg_right hF (by positivity))
  rw [div_mul_eq_mul_div, div_le_iff₀ hr]
  linarith only [h, mul_le_mul_of_nonneg_left hL hr.le]

theorem projection_prefix (ho : Odd n) (hr : n.totient ≤ 4*r)
    (x : ZMod n → ℝ) (he : ∀ i, x (-i) = x i) (hf : Prefix x ∧ Prefix (fun i => -x i))
    (a : Fin r → EuclideanSpace ℂ (ZMod n)) (ha : Orthonormal ℂ a)
    (hu : ∀ l k, ¬ IsUnit k → transform (a l) k = 0)
    (hl : ∀ i j, x i = x j → ∀ l, a l i = a l j) {m : ℝ} (A : Finset (ZMod n))
    (hA : Outer x m A) :
    (n : ℝ)/r*(∑ i ∈ A, projection a i i) ≤
      (1/4+7/4*(A.card/n:ℝ)+7/(4*Real.sqrt n))*A.card + ∑ i ∈ A, deviation i := by
  have hpos := Nat.totient_pos.mpr (NeZero.pos n)
  have hr₀ : 0 < r := by omega
  exact diagonal_arithmetic (Nat.cast_pos.mpr (NeZero.pos n)) (Nat.cast_pos.mpr hr₀)
    (by exact_mod_cast hr) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (sum_nonneg fun i _ => deviation_nonneg i)
    (projection_partition a ho x he ha hu hl A (hA.reflected he)) (hA.count ho hf)

/-- Projection and error estimates in the order required by the cubic
upper bound. The same deviation function works at every center `m`. -/
theorem diagonal (hn : 1 < n) (ho : Odd n) (hr : n.totient ≤ 4*r)
    (x : ZMod n → ℝ) (he : ∀ i, x (-i) = x i) (hf : Prefix x ∧ Prefix (fun i => -x i))
    (a : Fin r → EuclideanSpace ℂ (ZMod n)) (ha : Orthonormal ℂ a)
    (hu : ∀ l k, ¬IsUnit k → transform (a l) k = 0)
    (hl : ∀ i j, x i = x j → ∀ l, a l i = a l j) (m : ℝ) :
    let P := projection a
    (∀ i j, P i j = P j i) ∧ (∀ i, ∑ j, P i j = 0) ∧ (∑ i, P i i = (r : ℝ)) ∧
      (∀ A : Finset (ZMod n), (∑ i ∈ A, ∑ j ∈ A, P i j) ≤ A.card) ∧
      ∃ d : ZMod n → ℝ, (∀ i, 0 ≤ d i) ∧ (∑ i, d i^2 ≤ 4*(2 : ℝ)^n.primeFactors.card) ∧
        ∀ A : Finset (ZMod n), Outer x m A → 2*A.card ≤ n →
          (n : ℝ)/r*(∑ i ∈ A, P i i) ≤
            (1/4+7/4*(A.card/n:ℝ)+7/(4*Real.sqrt n))*A.card + ∑ i ∈ A, d i :=
  ⟨projection_symm a, projection_zero a hn hu, projection_trace a ha, projection_cap a ha,
    deviation, deviation_nonneg, deviation_sq, fun A hA _ =>
      projection_prefix ho hr x he hf a ha hu hl A hA⟩

end A36.Cubic
