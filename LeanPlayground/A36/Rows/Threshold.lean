module

public import LeanPlayground.A36.Rows.Average
public import LeanPlayground.A36.Rows.Five
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Uniform numerical bounds for the row decomposition -/

@[expose] public section

namespace A36.Rows

open Finset

variable {p m a r s x : ℕ} {u : ℕ → ℕ}

theorem Data.at_five (h : Data 5 m a 2 s x u) (hm : 17017 ≤ m) :
    1000*a < 330*m := by
  refine five hm h.half h.subset h.total u h.mono h.start h.sum h.tail ?_
  simpa only [Nat.cast_ofNat, show (2:ℝ)*2 = 4 by norm_num] using h.first

theorem Data.at_seven (h : Data 7 m a 3 s x u) (hm : 40000 ≤ m) :
    2000*a < 1120*m := by
  by_contra! hc
  have hs := h.sum
  have hx := h.total
  have hl := h.tail
  norm_num [sum_range_succ] at hs
  norm_num [show Ico 4 7 = ({4,5,6} : Finset ℕ) by decide +kernel] at hl
  have h₁ := h.mono (show 2 ≤ 5 by decide)
  have h₂ := h.mono (show 3 ≤ 6 by decide)
  have h₃ := h.mono (show 4 ≤ 7 by decide)
  have ht : 1000*(u 5+u 6+u 7) ≥ 1119*m := by omega
  have hu : 1000*(u 1) ≤ 762*m := by omega
  have hb := h.average (by decide) rfl hm (t := 373/1000) (U := 762/1000)
    (by norm_num) (by norm_num) (by
      norm_num [show Ico 4 7 = ({4,5,6} : Finset ℕ) by decide +kernel]
      linarith only [show (1000:ℝ)*(u 5+u 6+u 7) ≥ 1119*m by exact_mod_cast ht])
    (by linarith only [show (1000:ℝ)*(u 1) ≤ 762*m by exact_mod_cast hu]) (by norm_num)
  norm_num at hb
  linarith only [hb,show (1120:ℝ)*m ≤ 2000*a by exact_mod_cast hc,
    show (40000:ℝ) ≤ m by exact_mod_cast hm]

private theorem large_arithmetic {r : ℝ} (hr : 3 ≤ r) :
    (r-1/2)*((2*r-(2*r+1)*(48/125))/(2-48/125))+r*1/2+1/4+r/100 <
      2*r*r*(48/125) := by
  rw [show 2-(48:ℝ)/125 = 202/125 by norm_num, div_div_eq_mul_div]
  linarith [sq_nonneg (r-3),mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ r by linarith)]

/-- The estimate from the two orderings of the rows is uniform in
the prime. At seven the preceding lemma gives a better constant. -/
theorem Data.at_large (h : Data p m a r s x u) (hr : 3 ≤ r) (hp : p = 2*r+1)
    (hm : 40000 ≤ m) : 2000*a < 385*r*m := by
  by_contra! hc
  have hm' : (0:ℝ) < m := by positivity
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have he : 1000 * (∑ i ∈ Ico (r+1) p, u (i+1)) ≥ 384*r*m := by
    have htail := h.tail
    rw [mul_assoc] at hc ⊢
    have hh : 1000 ≤ r*m := le_trans (by decide : 1000 ≤ 3*40000) (Nat.mul_le_mul hr hm)
    omega
  have hb := h.average hr hp hm (t := 48/125) (U := 1)
    (by norm_num) (by norm_num) (by
      have hhe : (1000:ℝ) * (∑ i ∈ Ico (r+1) p, (u (i+1):ℝ)) ≥ 384*r*m := by
        exact_mod_cast he
      linarith only [hhe]) (by rw [mul_one]; exact_mod_cast h.start)
    (by rw [div_le_iff₀ (by norm_num : (0:ℝ)<2-48/125)]; linarith)
  dsimp only at hb
  have h1 := hb.trans_lt (mul_lt_mul_of_pos_left (large_arithmetic hr') hm')
  have h2 : 385*(r:ℝ)*m ≤ 2000*a := by exact_mod_cast hc
  linarith only [h1,mul_le_mul_of_nonneg_left h2 (show 0 ≤ (r:ℝ) by positivity),
    show (0:ℝ) ≤ r*r*m by positivity]

end A36.Rows
