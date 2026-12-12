module

public import LeanPlayground.A36.ThreePrime.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Capacity of the Fourier slices above a threshold

For a slice of size at most `d*p`, the part above `d*(p+1)/2` is at
most a fraction `(p-1)/(2*p)` of its size. The two ends of a valuation
cannot both exceed the threshold on the central slice.
-/

@[expose] public noncomputable section

namespace A36.Flags

open Finset ThreePrime

variable {m k : ℕ} [NeZero m] [NeZero k]

/-- The number of entries of `T` with first grid coordinate `l`. -/
def slice (hc : Nat.Coprime m k) (T : Finset (ZMod (m*k))) (l : ZMod m) : ℕ :=
  #{j : ZMod k | grid hc (l, j) ∈ T}

theorem sum_slice (hc : Nat.Coprime m k) (T : Finset (ZMod (m*k))) :
    ∑ l, slice hc T l = T.card := by
  simp only [slice, card_filter]
  have h := Fintype.sum_equiv (grid hc)
    (fun x => if grid hc x ∈ T then 1 else 0 : ZMod m × ZMod k → ℕ)
    (fun y => if y ∈ T then 1 else 0 : ZMod (m*k) → ℕ) (fun _ => rfl)
  rw [Fintype.sum_prod_type, ← card_filter, filter_mem_eq_inter, univ_inter] at h
  exact h

theorem slice_le (hc : Nat.Coprime m k) (T : Finset (ZMod (m*k))) (l : ZMod m) :
    slice hc T l ≤ k := (card_le_univ _).trans_eq (ZMod.card k)

theorem slice_disjoint (hc : Nat.Coprime m k) (T U : Finset (ZMod (m*k)))
    (hTU : Disjoint T U) (l : ZMod m) : slice hc T l + slice hc U l ≤ k := by
  unfold slice
  rw [← card_union_of_disjoint]
  · exact (card_le_univ _).trans_eq (ZMod.card k)
  · exact disjoint_left.mpr fun _ hx hy =>
      disjoint_left.mp hTU (mem_filter.mp hx).2 (mem_filter.mp hy).2

variable {d p : ℕ} [NeZero (d*p)]

omit [NeZero (d*p)] in
private theorem excess (hp : Odd p) {x : ℕ} (hx : x ≤ d*p) :
    2*p*(x - d*(p+1)/2) ≤ (p-1)*x := by
  have ht : 2 * (d*(p+1)/2) = d*(p+1) := by
    obtain ⟨r, hr⟩ := hp
    rw [hr, show d*(2*r+1+1) = 2*(d*(r+1)) by ring, Nat.mul_div_cancel_left _ (by decide)]
  by_cases h : x ≤ d*(p+1)/2
  · rw [Nat.sub_eq_zero_of_le h, mul_zero]
    exact Nat.zero_le _
  have hp' : 1 ≤ p := by obtain ⟨r, hr⟩ := hp; omega
  have hsub := Nat.sub_add_cancel (le_of_not_ge h)
  nlinarith only [Nat.mul_le_mul_left (p+1) hx, congrArg (p * ·) ht,
    congrArg (2*p * ·) hsub, congrArg (· * x) (Nat.sub_add_cancel hp')]

/-- Bound the total excess using the ambient density bound. -/
theorem capacity (hc : Nat.Coprime m (d*p)) (hp : Odd p)
    (T : Finset (ZMod (m*(d*p)))) (h : 2*p*T.card ≤ (p-1)*(m*(d*p))) :
    4*p^2*(∑ l, (slice hc T l - d*(p+1)/2)) ≤ (p-1)^2*(m*(d*p)) := by
  have hsum := sum_le_sum (s := univ) (fun l _ => excess hp (slice_le hc T l))
  rw [← mul_sum, ← mul_sum, sum_slice] at hsum
  exact (show 4*p^2*(∑ l, (slice hc T l - d*(p+1)/2)) =
    2*p*(2*p*(∑ l, (slice hc T l - d*(p+1)/2))) by ring).trans_le
    ((Nat.mul_le_mul_left (2*p) hsum).trans (by
      rw [mul_left_comm, sq, mul_assoc (p-1)]
      exact Nat.mul_le_mul_left _ h))

/-- Disjoint frequency supports can use the central slice above threshold
at most once in total. -/
theorem central (hc : Nat.Coprime m (d*p)) (T U : Finset (ZMod (m*(d*p))))
    (hTU : Disjoint T U) :
    (if d*(p+1)/2 < slice hc T 0 then 1 else 0) +
    (if d*(p+1)/2 < slice hc U 0 then 1 else 0) ≤ 1 := by
  have h := slice_disjoint hc T U hTU 0
  rw [mul_add, mul_one]
  split_ifs <;> omega

end A36.Flags
