module

public import LeanPlayground.A36.Flags.Capacity
public import LeanPlayground.A36.Flags.Second
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Controlling the second moment on the complementary axis

Sum the densities of the vertical fibers through the occupied points
on each horizontal line. This sum is bounded both by the number of
occupied points on the line and by the sum of all vertical densities.
The second bound gives a quantitative loss on lines above the threshold.
-/

@[expose] public section

namespace A36.Flags

open Finset ThreePrime

variable {m k : ℕ} [NeZero m] [NeZero k]

private theorem translate (hc : Nat.Coprime m k) (l i : ZMod m) (j : ZMod k) :
    grid hc (l, j) + ↑(m*k/m) * (i.val : ZMod (m*k)) = grid hc (l+i, j) := by
  rw [Nat.mul_div_cancel_left k (NeZero.pos m), grid_apply, grid_apply]
  simp only [ZMod.val_add, Nat.cast_add, Nat.cast_mul]
  have h : k * (l.val + i.val) % (m*k) = k * ((l.val + i.val) % m) := by
    rw [Nat.mul_comm m k, Nat.mul_mod_mul_left]
  rw [← Nat.cast_mul k ((l.val + i.val) % m), ← h, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add]
  ring

private noncomputable def profile (hc : Nat.Coprime m k) (T : Finset (ZMod (m*k)))
    (j : ZMod k) : ℝ := (#{l : ZMod m | grid hc (l, j) ∈ T} : ℝ) / m

private theorem second_rows (hc : Nat.Coprime m k) (T : Finset (ZMod (m*k))) :
    second m T = ∑ l : ZMod m, ∑ j : ZMod k with grid hc (l, j) ∈ T, profile hc T j := by
  let f (x : ZMod (m*k)) : ℝ :=
    (#{i : ZMod m | x + ↑(m*k/m) * ↑i.val ∈ T} : ℝ) / m
  have hf (l : ZMod m) (j : ZMod k) : f (grid hc (l,j)) = profile hc T j := by
    unfold f profile
    congr 2
    rw [card_filter, card_filter]
    refine Fintype.sum_equiv (Equiv.addLeft l) _ _ fun i => ?_
    rw [Equiv.coe_addLeft, translate]
  calc
    second m T = ∑ x, if x ∈ T then f x else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      rfl
    _ = ∑ x : ZMod m × ZMod k, if grid hc x ∈ T then f (grid hc x) else 0 :=
      (Fintype.sum_equiv (grid hc) _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [sum_filter, hf]

private theorem sum_profile (hc : Nat.Coprime m k) (T : Finset (ZMod (m*k))) :
    ∑ j, profile hc T j = (T.card : ℝ) / ((m*k : ℕ) : ℝ) * k := by
  have hc' : ∑ j : ZMod k, #{l : ZMod m | grid hc (l, j) ∈ T} = T.card := by
    simp only [card_filter]
    rw [sum_comm, ← sum_slice hc T]
    simp only [slice, card_filter]
  unfold profile
  simp only [div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv, ← div_eq_mul_inv, ← Nat.cast_sum, hc', Nat.cast_mul, ← div_div, div_mul_cancel₀ _
    (Nat.cast_ne_zero.mpr (NeZero.ne k))]

private theorem line_bound {p d x : ℕ} {t u : ℝ} (hp : Odd p) (hp1 : 1 < p) (hx : x ≤ d*p)
    (ht : t ≤ 1/2) (hu : u ≤ x) (hu' : u ≤ t * (↑(d*p : ℕ) : ℝ)) :
    u ≤ (x : ℝ) - (1-t) * (↑(x - d*(p+1)/2 : ℕ) : ℝ) * (2*p/(p-1:ℝ)) := by
  by_cases hs : x ≤ d*(p+1)/2
  · simpa only [Nat.sub_eq_zero_of_le hs, Nat.cast_zero, mul_zero, zero_mul, sub_zero] using hu
  have he : 2 * (d*(p+1)/2) = d*(p+1) := by
    obtain ⟨r, hr⟩ := hp
    rw [hr, show d*(2*r+1+1) = 2*(d*(r+1)) by ring, Nat.mul_div_cancel_left _ (by decide)]
  have he' : 2 * (↑(d*(p+1)/2 : ℕ) : ℝ) = (d : ℝ)*(p+1) := by exact_mod_cast he
  have hx' : (x : ℝ) ≤ (d : ℝ)*p := by exact_mod_cast hx
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp1
  have hpos : 0 ≤ (p : ℝ) + 1 - 2 * p * t := by
    linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) p)]
  refine hu'.trans ?_
  rw [Nat.cast_sub (le_of_not_ge hs), Nat.cast_mul, le_sub_comm, ← mul_div_assoc,
    div_le_iff₀ (sub_pos.mpr hp')]
  linarith only [mul_nonneg hpos (sub_nonneg.mpr hx'), congrArg
    (fun z : ℝ => z * p * (1-t)) he']

variable {d p : ℕ} [NeZero (d*p)]

/-- The excess of the length-`d*p` slices bounds the second moment on
the length-`m` slices from above. -/
theorem complement (hc : Nat.Coprime m (d*p)) (hp : Odd p) (hp1 : 1 < p)
    (T : Finset (ZMod (m*(d*p)))) (hT : 2*T.card ≤ m*(d*p)) :
    second m T ≤ (T.card : ℝ) - (1 - (T.card : ℝ) / ((m*(d*p) : ℕ) : ℝ)) *
      (∑ l, (↑(slice hc T l - d*(p+1)/2 : ℕ) : ℝ)) * (2*p/(p-1:ℝ)) := by
  let t := (T.card : ℝ) / ((m*(d*p) : ℕ) : ℝ)
  have ht : t ≤ 1/2 := by
    have hpos : 0 < ((m*(d*p) : ℕ) : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    unfold t
    rw [div_le_div_iff₀ hpos (by norm_num), one_mul, mul_comm]
    exact_mod_cast hT
  have hcard : (T.card : ℝ) = ∑ l, (slice hc T l : ℝ) := by
    rw [← Nat.cast_sum, sum_slice]
  rw [second_rows, mul_sum, sum_mul]
  conv_rhs => lhs; rw [hcard]
  rw [← sum_sub_distrib]
  refine sum_le_sum fun l _ => line_bound hp hp1 (slice_le hc T l) ht ?_ ?_
  · refine le_trans (sum_le_card_nsmul _ _ (1 : ℝ) ?_) (le_of_eq ?_)
    · intro j _
      rw [profile, div_le_one (Nat.cast_pos.mpr (NeZero.pos m))]
      exact_mod_cast (card_le_univ _).trans_eq (ZMod.card m)
    · rw [nsmul_eq_mul, mul_one]
      rfl
  · refine (sum_le_univ_sum_of_nonneg ?_).trans_eq (sum_profile hc T)
    intro j
    unfold profile
    positivity

end A36.Flags
