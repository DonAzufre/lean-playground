module

public import LeanPlayground.A36.Rows.Observation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total cost of a decreasing sequence of tile counts

Use the count at the middle position as a common breakpoint. Above it,
the chord ending at full occupancy bounds the ratio. Below it the chord
from zero suffices. A lower bound on the tail controls both the breakpoint
and the sum of the two bounds.
-/

@[expose] public section

namespace A36.Rows

open Finset

private theorem head_ratio {m c x : ℕ} (hm : 0 < m) (hcx : c ≤ x) (hxm : x ≤ m) :
    (2*(m:ℝ)-c) * ratio m x ≤ 2*(x:ℝ)-c := by
  have h₁ : (c:ℝ) ≤ x := by exact_mod_cast hcx
  have h₂ : (x:ℝ) ≤ m := by exact_mod_cast hxm
  have h₃ : 0 < (m:ℝ) := by positivity
  rw [ratio, ← mul_div_assoc, div_le_iff₀ (by linarith : 0 < 2*(m:ℝ)-x)]
  linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

private theorem tail_ratio {m c x : ℕ} (hm : 0 < m) (hxc : x ≤ c) (hxm : x ≤ m) :
    (2*(m:ℝ)-c) * ratio m x ≤ (x:ℝ) := by
  have h₁ : (x:ℝ) ≤ c := by exact_mod_cast hxc
  have h₂ : (x:ℝ) ≤ m := by exact_mod_cast hxm
  have h₃ : 0 < (m:ℝ) := by positivity
  rw [ratio, ← mul_div_assoc, div_le_iff₀ (by linarith : 0 < 2*(m:ℝ)-x)]
  linarith only [mul_le_mul_of_nonneg_right h₁ (show (0:ℝ) ≤ x by positivity)]

private theorem middle_bound {r m c t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (ht' : t ≤ 1/2) (hc : m*t ≤ c) :
    2*r*m-r*m*t-(r+1)*c ≤ (2*m-c)*((2*r-(2*r+1)*t)/(2-t)) := by
  rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < 2-t)]
  linarith only [mul_nonneg (show 0 ≤ 2+r*t by positivity) (sub_nonneg.mpr hc)]

/-- Sum the observation ratios when the last `r` positions hold at
least a fraction `t` of the available mass. -/
theorem ratio_sum {r p m : ℕ} (hr : 3 ≤ r) (hp : p = 2*r+1) (hm : 0 < m)
    (u : ℕ → ℕ) (hu : Antitone u) (h₁ : u 1 ≤ m)
    (hsum : (∑ i ∈ range p, u (i+1)) ≤ r*m)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hl : (r:ℝ)*m*t ≤ ∑ i ∈ Ico (r+1) p, (u (i+1):ℝ)) :
    (∑ i ∈ range p, ratio m (u (i+1))) ≤ (2*(r:ℝ)-(2*r+1)*t)/(2-t) := by
  let c := u (r+1)
  have hmax (i : ℕ) : u (i+1) ≤ m := (hu (by omega : 1 ≤ i+1)).trans h₁
  have hle (i : ℕ) (hi : i ∈ Ico (r+1) p) : u (i+1) ≤ c :=
    hu ((mem_Ico.mp hi).1.trans (Nat.le_succ _))
  have hc : (m:ℝ)*t ≤ c := by
    have h := sum_le_sum (s := Ico (r+1) p) fun i hi =>
      (Nat.cast_le (α := ℝ)).mpr (hle i hi)
    rw [sum_const, Nat.card_Ico, show p-(r+1) = r by omega, nsmul_eq_mul] at h
    rw [mul_assoc] at hl
    exact le_of_mul_le_mul_left (hl.trans h) (by positivity)
  have hhead := sum_le_sum (s := range (r+1)) fun i hi =>
    head_ratio hm (show c ≤ u (i+1) from hu (mem_range.mp hi)) (hmax i)
  have htail := sum_le_sum (s := Ico (r+1) p) fun i hi =>
    tail_ratio hm (hle i hi) (hmax i)
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    ← mul_sum, ← mul_sum] at hhead
  rw [← mul_sum] at htail
  have htotal : (∑ i ∈ range p, (u (i+1):ℝ)) ≤ (r:ℝ)*m := by exact_mod_cast hsum
  have hrp : r+1 ≤ p := by omega
  have hp₀ : 0 < 2*(m:ℝ)-c := by
    have hcm : (c:ℝ) ≤ m := Nat.cast_le.mpr (hmax r)
    linarith [show 0 < (m:ℝ) by positivity]
  rw [← sum_range_add_sum_Ico _ hrp] at htotal ⊢
  apply le_of_mul_le_mul_left _ hp₀
  refine le_trans ?_ (middle_bound (show (0:ℝ) ≤ r by positivity) ht ht' hc)
  linarith only [hhead, htail, htotal, hl]

private theorem split_pairs (v : ℕ → ℝ) (r : ℕ) :
    (∑ j ∈ range r, v (2*j+2)) + (∑ j ∈ range r, v (2*j+1)) =
      ∑ i ∈ range (2*r), v (i+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ]
    linarith

/-- Separate the odd and even positions, omitting the final tile count. -/
theorem ratio_split {r p : ℕ} (hp : p = 2*r+1) (m : ℕ) (u : ℕ → ℕ) :
    (∑ j ∈ range r, ratio m (u (2*j+2))) + (∑ j ∈ range r, ratio m (u (2*j+1))) =
      (∑ i ∈ range p, ratio m (u (i+1))) - ratio m (u p) := by
  rw [hp, sum_range_succ, add_sub_cancel_right]
  exact split_pairs (fun i => ratio m (u i)) r

end A36.Rows
