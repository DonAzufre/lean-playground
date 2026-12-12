module

public import LeanPlayground.A36.Flags.Capacity
public import LeanPlayground.A36.Flags.Second
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second moments and slice excess

In grid coordinates the occupied fraction of the progression through
a point depends only on its first coordinate. Summing over that fiber
therefore contributes the square of its cardinality divided by its length.
-/

@[expose] public section

namespace A36.Flags

open Finset ThreePrime

variable {m k : ℕ} [NeZero m] [NeZero k]

private theorem grid_translate (hc : Nat.Coprime m k) (l : ZMod m) (j i : ZMod k) :
    grid hc (l, j) + ↑(m*k/k) * (i.val : ZMod (m*k)) = grid hc (l, j+i) := by
  rw [Nat.mul_div_cancel m (NeZero.pos k), grid_apply, grid_apply]
  simp only [ZMod.val_add, Nat.cast_add, Nat.cast_mul]
  rw [← Nat.cast_mul m ((j.val + i.val) % k), ← Nat.mul_mod_mul_left, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add]
  ring

private theorem through_point (hc : Nat.Coprime m k) (T : Finset (ZMod (m*k)))
    (l : ZMod m) (j : ZMod k) :
    #{i : ZMod k | grid hc (l, j) + ↑(m*k/k) * ↑i.val ∈ T} = slice hc T l := by
  rw [slice, card_filter, card_filter]
  refine Fintype.sum_equiv (Equiv.addLeft j) _ _ fun i => ?_
  rw [Equiv.coe_addLeft, grid_translate]

/-- Rewrite the second moment as the sum of the squared slice sizes
divided by the common slice length. -/
theorem second_slice (hc : Nat.Coprime m k) (T : Finset (ZMod (m*k))) :
    second k T = ∑ l, (slice hc T l : ℝ) ^ 2 / k := by
  let f (x : ZMod (m*k)) : ℝ :=
    (#{i : ZMod k | x + ↑(m*k/k) * ↑i.val ∈ T} : ℝ) / k
  calc
    second k T = ∑ x, if x ∈ T then f x else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      rfl
    _ = ∑ x : ZMod m × ZMod k, if grid hc x ∈ T then f (grid hc x) else 0 :=
      (Fintype.sum_equiv (grid hc) _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun l _ => ?_
      simp only [f, through_point hc T]
      rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, sq]
      rfl

variable {d p : ℕ} [NeZero (d*p)]

omit [NeZero (d*p)] in
private theorem excess_quad (hp : Odd p) {x : ℕ} (hx : x ≤ d*p) :
    2*p*(x - d*(p+1)/2)*(d*p) ≤ (p-1)*x^2 := by
  by_cases h : x ≤ d*(p+1)/2
  · simp [Nat.sub_eq_zero_of_le h]
  have ht : 2 * (d*(p+1)/2) = d*(p+1) := by
    obtain ⟨r, hr⟩ := hp
    rw [hr, show d*(2*r+1+1) = 2*(d*(r+1)) by ring, Nat.mul_div_cancel_left _ (by decide)]
  have hp' : 1 ≤ p := by obtain ⟨r, hr⟩ := hp; omega
  have hsq : 0 ≤ ((p : ℤ) - 1) * ((d : ℤ)*p - x)^2 :=
    mul_nonneg (by omega) (sq_nonneg _)
  nlinarith only [hsq, Nat.mul_le_mul_left (d*p) hx,
    congrArg (fun z => z * x^2) (Nat.sub_add_cancel hp'),
    congrArg (fun z => p * z * (d*p)) ht,
    congrArg (fun z => 2*p*z*(d*p)) (Nat.sub_add_cancel (le_of_not_ge h))]

/-- The second moment controls the total excess of the long slices. -/
theorem excess_second (hc : Nat.Coprime m (d*p)) (hp : Odd p)
    (T : Finset (ZMod (m*(d*p)))) :
    (2 : ℝ) * p * ∑ l, ((slice hc T l - d*(p+1)/2 : ℕ) : ℝ) ≤
      (p - 1 : ℝ) * second (d*p) T := by
  rw [second_slice hc, mul_sum, mul_sum]
  refine sum_le_sum fun l _ => ?_
  have hdp : 0 < ((d*p : ℕ) : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [← mul_div_assoc, le_div_iff₀ hdp]
  have hp' : 1 ≤ p := by obtain ⟨r, hr⟩ := hp; omega
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp']
  exact_mod_cast excess_quad hp (slice_le hc T l)

end A36.Flags
