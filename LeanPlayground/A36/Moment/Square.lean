module

public import LeanPlayground.A36.Moment.Bessel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Ordinary and reflected traces of the shifted square -/

@[expose] public noncomputable section

namespace A36.Moment

open Finset ThreePrime

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem double_zero (ho : Odd n) (x : ZMod n) : x = -x ↔ x = 0 := by
  constructor
  · intro h
    apply double_injective ho
    change 2*x = 2*0
    rw [two_mul, mul_zero]
    exact eq_neg_iff_add_eq_zero.mp h
  · rintro rfl
    simp

private theorem diagonal {S T : Finset (ZMod n)} (hT : ∀ i, -i ∈ T ↔ i ∈ T)
    (c b : ℝ) {x : ZMod n} (hx : x ∈ S) :
    ∑ y ∈ S, row T c b (x-y)^2 =
      c^2 + 2*c*b*T.card + b^2 * ∑ y ∈ S, ‖∑ k ∈ T, character (k*(x-y))‖^2 := by
  have step (y : ZMod n) : row T c b (x-y)^2 =
      (if x=y then c^2 + 2*c*b*T.card else 0) +
      b^2 * ‖∑ k ∈ T, character (k*(x-y))‖^2 := by
    simp only [row, sub_eq_zero, ← coeff_sq hT]
    by_cases h : x = y
    · subst y
      simp [coeff_zero]
      ring
    · simp [h, mul_pow]
  simp_rw [step, sum_add_distrib, sum_ite_eq_of_mem _ x _ hx, ← mul_sum]

private theorem cross (ho : Odd n) {S : Finset (ZMod n)} (hS : ∀ i, -i ∈ S ↔ i ∈ S)
    (T : Finset (ZMod n)) (c b : ℝ) {x : ZMod n} (hx : x ∈ S) :
    ∑ y ∈ S, row T c b (x+y)*row T c b (x-y) =
      (if x=0 then c^2 else 0) + 2*c*b*coeff T (2*x) +
      b^2 * ∑ y ∈ S, coeff T (x+y)*coeff T (x-y) := by
  have step (y : ZMod n) : row T c b (x+y)*row T c b (x-y) =
      (if x=y then (if x=0 then c^2 else 0) + c*b*coeff T (2*x) else 0) +
      (if -x=y then c*b*coeff T (2*x) else 0) +
      b^2 * (coeff T (x+y)*coeff T (x-y)) := by
    simp only [row, sub_eq_zero, ← neg_eq_iff_add_eq_zero]
    by_cases h : x = y
    · subst y
      simp only [ite_true, sub_self, ← two_mul, show -x=x ↔ x=0 from
        (eq_comm.trans (double_zero ho x))]
      split
      · subst x; simp; ring
      · ring
    · by_cases h' : -x = y
      · subst y
        simp [h, sub_neg_eq_add, ← two_mul]
        ring
      · simp [h, h']
        ring
  simp_rw [step, sum_add_distrib, sum_ite_eq_of_mem _ x _ hx,
    sum_ite_eq_of_mem _ (-x) _ ((hS _).mpr hx), ← mul_sum]
  ring

private theorem square_row (ho : Odd n) {S T : Finset (ZMod n)}
    (hS : ∀ i, -i ∈ S ↔ i ∈ S) (hT : ∀ i, -i ∈ T ↔ i ∈ T)
    (c b : ℝ) {x : ZMod n} (hx : x ∈ S) :
    ∑ y ∈ S, (row T c b (x-y)+row T c b (x+y))^2 =
      2 * ((c^2 + 2*c*b*T.card + b^2 * ∑ y ∈ S, ‖∑ k ∈ T, character (k*(x-y))‖^2) +
      ((if x=0 then c^2 else 0) + 2*c*b*coeff T (2*x) +
      b^2 * ∑ y ∈ S, coeff T (x+y)*coeff T (x-y))) := by
  rw [← diagonal hT c b hx, ← cross ho hS T c b hx]
  have h := sum_neg hS fun y => row T c b (x-y)^2
  simp only [sub_neg_eq_add] at h
  have step (a d : ℝ) : (a+d)^2 = a^2 + d^2 + 2*(d*a) := by ring
  simp_rw [step, sum_add_distrib, ← mul_sum, h]
  ring

theorem square {ι : Type} [Fintype ι] (ho : Odd n) (S T : Finset (ZMod n))
    (hS : ∀ i, -i ∈ S ↔ i ∈ S) (hT : ∀ i, -i ∈ T ↔ i ∈ T)
    (f : ι → ZMod n → ℂ) (hli : LinearIndependent ℂ f)
    (he : ∀ i j, f i (-j) = f i j)
    (hs : ∀ i j, f i j ≠ 0 → j ∈ S) (ht : ∀ i j, transform (f i) j ≠ 0 → j ∈ T)
    (c b : ℝ) :
    2*(c+b*n)^2 * Fintype.card ι ≤
      S.card*(c^2+2*c*b*T.card)+b^2*main S T+c^2+2*c*b*first S T+b^2*reflected S T := by
  have h := bessel S T hT f hli he hs ht c b
  rw [sum_congr rfl (fun x hx => square_row ho hS hT c b hx)] at h
  have hc : (∑ x ∈ S, if x = 0 then c^2 else 0) ≤ c^2 := by
    rw [sum_ite_eq']
    split
    · exact le_rfl
    · exact sq_nonneg _
  simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at h
  unfold main first reflected
  linarith only [h,hc]

end A36.Moment
