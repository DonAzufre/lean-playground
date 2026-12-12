module

public import LeanPlayground.A36.Rows.Bounds
public import LeanPlayground.A36.Rows.Ratio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Averaging the two positions of the central row

The joint estimate involves the full sum of the ratios, with a
subtraction for the final tile count. That subtraction offsets the
cost of observing the central row last.
-/

@[expose] public section

namespace A36.Rows

open Finset

private theorem center_est {m x u : ℕ} (hm : 40000 ≤ m) (hx : 2*x ≤ m) (hu : u ≤ m) :
    2*(m:ℝ)*central m x u ≤ (x:ℝ)*u + (m:ℝ)^2/200 := by
  have hp : (40000:ℝ) ≤ m := by exact_mod_cast hm
  have h : 0 < (m:ℝ) := by linarith
  have hx' : (x:ℝ) ≤ m := by exact_mod_cast (show x ≤ m by omega)
  have hu' : (u:ℝ) ≤ m := by exact_mod_cast hu
  rw [central, mul_div_cancel₀ _ (by positivity)]
  gcongr
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left hx' h.le) hu'
    (Nat.cast_nonneg _) (mul_nonneg h.le h.le)
  linarith only [h₁, mul_le_mul_of_nonneg_left hp (show 0 ≤ (m:ℝ)^3 by positivity)]

private theorem average_real {m r x s u v a C D F U V W : ℝ}
    (hm : 0 < m) (hr : 3 ≤ r) (hx : 0 ≤ x) (hx' : 2*x ≤ m)
    (hs : x ≤ s) (hs' : s ≤ r*m) (hu : u ≤ m*U) (hv : 0 ≤ v) (hv' : v ≤ m)
    (hc : 2*m*C ≤ x*u + m^2/200) (hd : 2*m*D ≤ x*v + m^2/200)
    (h₁ : 2*r*a ≤ 2*r*C + (s-x)*V) (h₂ : 2*r*a ≤ 2*r*D + (s-x)*W)
    (h₃ : m*(V+W) ≤ m*F-v/2) (hf : 1/2 ≤ F) (hU : F ≤ r*U) :
    4*r*a ≤ m*((r-1/2)*F+r*U/2+1/4+r/100) := by
  have hr0 : 0 ≤ r := by linarith
  have hF : 0 ≤ m*F-v/2 := by linarith [mul_le_mul_of_nonneg_left hf hm.le]
  have step := mul_le_mul h₃ (sub_le_sub_right hs' x) (sub_nonneg.mpr hs) hF
  have edge := mul_le_mul_of_nonneg_right hu (mul_nonneg hr0 hx)
  have delta := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hx' (sub_nonneg.mpr hU)) hm.le
  have diag := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hx' hv) hr0
  have extra := mul_le_mul hx' hv' hv hm.le
  apply le_of_mul_le_mul_left _ hm
  linarith only [step,edge,delta,diag,extra,mul_le_mul_of_nonneg_left hc hr0,
    mul_le_mul_of_nonneg_left hd hr0,mul_le_mul_of_nonneg_left h₁ hm.le,
    mul_le_mul_of_nonneg_left h₂ hm.le]

variable {p m a r s x : ℕ} {u : ℕ → ℕ}

theorem Data.average (h : Data p m a r s x u) (hr : 3 ≤ r) (hp : p = 2*r+1)
    (hm : 40000 ≤ m) {t U : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hl : (r:ℝ)*m*t ≤ (∑ i ∈ Ico (r+1) p, (u (i+1):ℝ)))
    (hu : (u 1:ℝ) ≤ m*U)
    (hU : (2*(r:ℝ)-(2*r+1)*t)/(2-t) ≤ r*U) :
    let F := (2*(r:ℝ)-(2*r+1)*t)/(2-t)
    4*(r:ℝ)*a ≤ m*((r-1/2)*F+r*U/2+1/4+r/100) := by
  let F := (2*(r:ℝ)-(2*r+1)*t)/(2-t)
  have h₀ : 0 < (m:ℝ) := by positivity
  have hr' : 3 ≤ (r:ℝ) := by exact_mod_cast hr
  have hv := (h.mono (show 1 ≤ p by omega)).trans h.start
  have hv' : (u p:ℝ) ≤ m := by exact_mod_cast hv
  have hb : 1/2 ≤ F := by
    unfold F
    rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 2)
      (show 0 < 2-t by linarith)]
    linarith [mul_le_mul_of_nonneg_left ht' (show 0 ≤ (r:ℝ) by positivity)]
  refine average_real h₀ hr' (Nat.cast_nonneg x) (by exact_mod_cast h.half)
    (by exact_mod_cast h.subset) (by exact_mod_cast h.total) hu (Nat.cast_nonneg (u p)) hv'
    (center_est hm h.half h.start) (center_est hm h.half hv) h.first h.last ?_ hb hU
  rw [ratio_split hp]
  have hf := ratio_sum hr hp (by omega) u h.mono h.start (h.sum.trans_le h.total) ht ht' hl
  have hv₀ : (u p:ℝ)/2 ≤ m*ratio m (u p) := by
    rw [ratio, ← mul_div_assoc, le_div_iff₀ (by linarith)]
    linarith [sq_nonneg (u p : ℝ)]
  linarith only [hv₀,mul_le_mul_of_nonneg_left hf h₀.le]

end A36.Rows
