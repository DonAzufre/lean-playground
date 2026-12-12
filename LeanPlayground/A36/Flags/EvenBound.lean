module

public import LeanPlayground.A36.Flags.Trace
import Mathlib.Tactic.Positivity

/-! # A uniform bound for the reflection term in the even trace

On an odd cycle, multiplication by two permutes the frequencies. The
reflection term is controlled by Cauchy–Schwarz and the Fourier energy
of the indicator of the frequency support.
-/

@[expose] public section

namespace A36.Flags

open Finset ThreePrime

variable {n : ℕ} [NeZero n]

private theorem reflection_bound (ho : Odd n) (S T : Finset (ZMod n)) :
    ∑ x ∈ S, ∑ y ∈ T, (character (2*x*y)).re ≤ Real.sqrt (n * S.card * T.card) := by
  let v : EuclideanSpace ℂ (ZMod n) := WithLp.toLp 2 fun y => if y ∈ T then 1 else 0
  have hv : ‖v‖ ^ 2 = (T.card : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [v, apply_ite]
  have hf (x : ZMod n) : transform v (2*x) = ∑ y ∈ T, character (2*x*y) := by
    simp [transform, v, ite_mul]
  have htwo : IsUnit (2 : ZMod n) := by
    simpa using (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_left.mpr ho)
  have hinj : Function.Injective (fun x : ZMod n => 2*x) := fun _ _ h => htwo.mul_left_cancel h
  have hsum : ∑ x, ‖transform v (2*x)‖ ^ 2 = (n : ℝ) * T.card := by
    rw [← hv, ← parseval]
    exact Fintype.sum_equiv (Equiv.ofBijective _
      (Finite.injective_iff_bijective.mp hinj)) _ _ fun _ => rfl
  refine le_trans (b := ∑ x ∈ S, ‖transform v (2*x)‖) (sum_le_sum ?_) ?_
  · intro x _
    rw [hf, ← Complex.re_sum]
    exact Complex.re_le_norm _
  apply Real.le_sqrt_of_sq_le
  have hc := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun x => ‖transform v (2*x)‖)
  simp only [one_pow, one_mul, sum_const, nsmul_eq_mul, mul_one] at hc
  refine hc.trans ?_
  rw [mul_comm (n : ℝ), mul_assoc, ← hsum]
  exact mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (by positivity)

/-- A dimension estimate in terms only of the two support sizes. -/
theorem even_bound {ι : Type} [Fintype ι] (ho : Odd n) (S T : Finset (ZMod n))
    (f : ι → ZMod n → ℂ) (hli : LinearIndependent ℂ f) (he : ∀ i j, f i (-j) = f i j)
    (hs : ∀ i j, f i j ≠ 0 → j ∈ S) (ht : ∀ i j, transform (f i) j ≠ 0 → j ∈ T) :
    (2 : ℝ) * n * Fintype.card ι ≤ (S.card : ℝ) * T.card +
      Real.sqrt (n * S.card * T.card) :=
  (trace_bound S T f hli he (fun i j hj => not_ne_iff.mp (mt (hs i j) hj))
    (fun i j hj => not_ne_iff.mp (mt (ht i j) hj))).trans
      (add_le_add le_rfl (reflection_bound ho S T))

end A36.Flags
