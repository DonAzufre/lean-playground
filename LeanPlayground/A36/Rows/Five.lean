module

public import LeanPlayground.A36.Rows.Observation
import Mathlib.Tactic.Linarith

/-!
# The five-row arithmetic estimate

The two largest occupation counts beyond the middle threshold force
the earlier frequency layers to be small. On the resulting intervals
we bound the two row costs by affine functions, with slopes chosen so
the bound on twice the second layer plus the fourth can be used directly.
-/

@[expose] public section

namespace A36.Rows

open Finset

private theorem costs {m v w : ℝ} (hm : 0 < m)
    (hw : 329/1000*m ≤ w) (hvw : w ≤ v) (hs : 2*v+w ≤ 1341/1000*m) :
    3*m/2 * (v/(2*m-v) + w/(2*m-w)) ≤ v+w - 3/100*m := by
  have hwm : w ≤ 447/1000*m := by linarith
  have hvm : v ≤ 506/1000*m := by linarith
  have h₄ : 3*m/2 * (w/(2*m-w)) ≤ 115/100*w - 8205/100000*m := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    linarith only [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hwm),
      mul_le_mul_of_nonneg_left hw hm.le, mul_le_mul_of_nonneg_left hwm hm.le, sq_nonneg m]
  rw [mul_add]
  by_cases hv : v ≤ 447/1000*m
  · have h₂ : 3*m/2 * (v/(2*m-v)) ≤ v - 15/1000*m := by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      linarith only [mul_nonneg (sub_nonneg.mpr (hw.trans hvw)) (sub_nonneg.mpr hv),
        mul_le_mul_of_nonneg_left hv hm.le, sq_nonneg m]
    linarith
  · have h₂ : 3*m/2 * (v/(2*m-v)) ≤ 13/10*v - 1491/10000*m := by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      linarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hv)) (sub_nonneg.mpr hvm),
        mul_le_mul_of_nonneg_left (le_of_not_ge hv) hm.le,
        mul_le_mul_of_nonneg_left hvm hm.le, sq_nonneg m]
    linarith

private theorem ratio_est {m y u : ℝ} (hm : 0 < m) (hy : 0 ≤ y)
    (hyu : y ≤ u) (hu : u ≤ m) : 0 ≤ y/(2*m-y) ∧ m*(y/(2*m-y)) ≤ u := by
  have hpos : 0 < 2*m-y := by linarith
  refine ⟨div_nonneg hy hpos.le, le_trans ?_ hyu⟩
  rw [← mul_div_assoc, div_le_iff₀ hpos]
  linarith only [mul_le_mul_of_nonneg_left (hyu.trans hu) hy]

private theorem five_real {m a x s u v w : ℝ} (hm : 17017 ≤ m)
    (hx : 2*x ≤ m) (hs : s ≤ 2*m)
    (hu : u ≤ 682/1000*m) (hw : 329/1000*m ≤ w) (hvw : w ≤ v)
    (huv : v ≤ u) (hvw' : 2*v+w ≤ 1341/1000*m) (hsum : u+v+w ≤ 13401/10000*m)
    (hbound : 4*a ≤ 4*((x*u + Real.sqrt (m*x*u))/(2*m)) +
      (s-x)*(v/(2*m-v) + w/(2*m-w))) :
    1000*a < 330*m := by
  have hm0 : 0 < m := by linarith
  have hw0 : 0 ≤ w := by linarith
  have hu0 : 0 ≤ u := hw0.trans (hvw.trans huv)
  have hroot : Real.sqrt (m*x*u) ≤ 45/10000*m^2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have h := mul_le_mul_of_nonneg_left (mul_le_mul hx hu hu0 hm0.le) hm0.le
    linarith only [h, mul_le_mul_of_nonneg_left hm (show 0 ≤ m^3 by positivity),
      show 0 ≤ m^3 by positivity]
  have hr := costs hm0 hw hvw hvw'
  have hu' : u ≤ m := by linarith
  obtain ⟨hr₂,h₂⟩ := ratio_est hm0 (hw0.trans hvw) huv hu'
  obtain ⟨hr₄,h₄⟩ := ratio_est hm0 hw0 (hvw.trans huv) hu'
  let R := v/(2*m-v) + w/(2*m-w)
  have hR : 0 ≤ 2*u-m*R := by unfold R; linarith only [h₂,h₄]
  have hmain : 4*a*m ≤ 2*(x*u + Real.sqrt (m*x*u)) + (s-x)*R*m := by
    have h : 4*a - (s-x)*R ≤ 4*((x*u + Real.sqrt (m*x*u))/(2*m)) :=
      sub_le_iff_le_add.mpr hbound
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at h
    linarith only [h]
  have hxy := mul_le_mul_of_nonneg_right hx hR
  have hsv := mul_le_mul_of_nonneg_right hs (mul_nonneg (add_nonneg hr₂ hr₄) hm0.le)
  unfold R at hmain hxy
  apply lt_of_mul_lt_mul_right _ hm0.le
  linarith only [hmain,hxy,hsv,hroot,mul_le_mul_of_nonneg_left hr hm0.le,
    mul_le_mul_of_nonneg_left hsum hm0.le,sq_pos_of_pos hm0]

/-- For five spatial rows, the rank estimate and the necessary tail
size force dimension strictly below 33 percent of the row length. -/
theorem five {m a x s : ℕ} (hm : 17017 ≤ m) (hx : 2*x ≤ m) (_hs : x ≤ s) (hs' : s ≤ 2*m)
    (u : ℕ → ℕ) (hu : Antitone u) (hu1 : u 1 ≤ m)
    (hsum : ∑ i ∈ range 5, u (i+1) = s)
    (htail : 2*a ≤ (∑ i ∈ Ico 3 5, u (i+1)) + 1)
    (hbound : (4:ℝ)*a ≤ 4*central m x (u 1) +
      ((s:ℝ)-x) * (∑ j ∈ range 2, ratio m (u (2*j+2)))) :
    1000*a < 330*m := by
  by_contra! h
  norm_num [sum_range_succ] at hsum
  norm_num [show Ico 3 5 = ({3,4} : Finset ℕ) by decide +kernel] at htail
  norm_num [sum_range_succ] at hbound
  have h₁ := hu (show 1 ≤ (2:ℕ) by decide)
  have h₂ := hu (show 2 ≤ (3:ℕ) by decide)
  have h₃ := hu (show 3 ≤ (4:ℕ) by decide)
  have h₄ := hu (show 4 ≤ (5:ℕ) by decide)
  have h₅ : (u 1:ℝ) ≤ 682/1000*m := by
    linarith only [show (1000:ℝ)*u 1 ≤ 682*m by exact_mod_cast (show 1000*u 1 ≤ 682*m by omega)]
  have h₆ : 329/1000*(m:ℝ) ≤ u 4 := by
    linarith only [show (329:ℝ)*m ≤ 1000*u 4 by exact_mod_cast (show 329*m ≤ 1000*u 4 by omega)]
  have h₇ : (2:ℝ)*u 2+u 4 ≤ 1341/1000*m := by
    linarith only [show (1000:ℝ)*(2*u 2+u 4) ≤ 1341*m by
      exact_mod_cast (show 1000*(2*u 2+u 4) ≤ 1341*m by omega)]
  have h₈ : (u 1:ℝ)+u 2+u 4 ≤ 13401/10000*m := by
    linarith only [show (10000:ℝ)*(u 1+u 2+u 4) ≤ 13401*m by
      exact_mod_cast (show 10000*(u 1+u 2+u 4) ≤ 13401*m by omega)]
  have H := five_real (m := m) (s := s) (x := x) (a := a) (u := u 1)
    (v := u 2) (w := u 4) (by exact_mod_cast hm) (by exact_mod_cast hx)
    (by exact_mod_cast hs') h₅ h₆ (by exact_mod_cast (h₃.trans h₂)) (by exact_mod_cast h₁)
    h₇ h₈ hbound
  exact h.not_gt (by exact_mod_cast H)

end A36.Rows
