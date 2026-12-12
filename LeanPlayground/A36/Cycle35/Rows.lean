module

public import LeanPlayground.A36.Cycle35.Minor
public import LeanPlayground.A36.ThreePrime.Rows

/-!
# A lower bound on the union of row supports for the 35-cycle

For any `k` rows, cancel `k - 1` selected frequencies by a linear
combination of the rows. Its support lies in the union of their supports.
-/

@[expose] public section

namespace A36.Cycle35

open PrimePower Finset Polynomial
open scoped Classical

variable {K : Type*} [Field K] [CharP K 7]

/-- Keep a combination of the rows in `I` that kills every frequency in `J`.
A column with exactly one nonzero entry in `I` certifies that it is nonzero. -/
theorem rows (w : K) (hw : IsPrimitiveRoot w 5)
    (B : ZMod 5 → ZMod 7 → K) (A : ZMod 5 → ℕ)
    (hd : ∀ l : ZMod 5, (X - 1) ^ (7 - A l) ∣
      poly (fun j => ∑ r : ZMod 5, B r j * w ^ (l.val * r.val)))
    (I J : Finset (ZMod 5)) (hIJ : I.card = J.card + 1)
    (hs : ∃ j, ∃ r ∈ I, B r j ≠ 0 ∧ ∀ s ∈ I, B s j ≠ 0 → s = r)
    (m : ℕ) (hb : ∀ l ∉ J, A l ≤ m) :
    8 ≤ #{j | ∃ r ∈ I, B r j ≠ 0} + m := by
  obtain ⟨c, hc, hzero⟩ := exists_exact_neg hw I J hIJ
  let u (j : ZMod 7) := ∑ r : ZMod 5, c r * B r j
  have hu : ∃ j, u j ≠ 0 := by
    obtain ⟨j, r, hr, hrj, hall⟩ := hs
    refine ⟨j, ?_⟩
    unfold u
    rw [Finset.sum_eq_single_of_mem r (mem_univ _)]
    · exact mul_ne_zero ((hc r).mpr hr) hrj
    intro s _ hne
    by_contra h
    exact hne (hall s ((hc s).mp (left_ne_zero_of_mul h)) (right_ne_zero_of_mul h))
  have h5 : ((5 : ℕ) : K) ≠ 0 := mt (CharP.cast_eq_zero_iff K 7 5).mp (by decide)
  have hdiv : (X - 1) ^ (7 - m) ∣ poly u := by
    refine ThreePrime.combination hw h5 B A hd c m fun l hl => hzero l ?_
    exact by_contra fun h => hl.not_ge (hb l h)
  refine (ThreePrime.row_weight hu hdiv).trans (Nat.add_le_add_right ?_ _)
  apply card_le_card
  intro j hj
  obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero (mem_filter.mp hj).2
  exact mem_filter.mpr ⟨mem_univ _, r, (hc r).mp (left_ne_zero_of_mul hr),
    right_ne_zero_of_mul hr⟩

end A36.Cycle35
