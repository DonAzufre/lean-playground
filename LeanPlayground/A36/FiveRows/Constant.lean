module

public import LeanPlayground.A36.FiveRows.Width
public import LeanPlayground.A36.ThreePrime.Rows
import Mathlib.Algebra.Field.ZMod

/-!
# A constant nonzero Fourier mode on the five-by-p grid

By reflection the opposite mode is the same constant. The two character
equations determine a column with at most two nonzero entries when its
support is fixed. A singleton column must then lie in row zero, and no
two-entry column can meet that row.
-/

@[expose] public section

namespace A36.FiveRows

open Finset PrimePower Polynomial
open scoped Classical

variable {K : Type*} [Field K] {p : ℕ} [NeZero p]

private theorem det_ne {w : K} (hw : IsPrimitiveRoot w 5)
    {l r s : ZMod 5} (hl : l ≠ 0) (hrs : r ≠ s) :
    w ^ (l.val * r.val) * w ^ (l.val * (-s).val) -
      w ^ (l.val * (-r).val) * w ^ (l.val * s.val) ≠ 0 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp (i : ℕ) : w ^ (i % 5) = w ^ i := by rw [hw.eq_orderOf, pow_mod_orderOf]
  have prod (a b : ZMod 5) :
      w ^ (l.val * a.val) * w ^ (l.val * b.val) = w ^ (l * (a + b)).val := by
    rw [← pow_add, ← Nat.mul_add, ZMod.val_mul, hp, ZMod.val_add,
      Nat.mul_comm l.val ((a.val + b.val) % 5), pow_mul w _ l.val, hp, ← pow_mul, Nat.mul_comm]
  rw [prod, prod, Ne, sub_eq_zero]
  intro he
  have hh := ZMod.val_injective 5 (hw.pow_inj (l * (r + -s)).val_lt (l * (-r + s)).val_lt he)
  have he' := mul_left_cancel₀ hl hh
  exact hrs ((by decide : ∀ r s : ZMod 5, r + -s = -r + s → r = s) r s he')

/-- Eliminate the entry at `s`. If at most one other entry is left,
the opposite modes force that entry to vanish. -/
private theorem column {w : K} (hw : IsPrimitiveRoot w 5) {l : ZMod 5} (hl : l ≠ 0)
    (v : ZMod 5 → K) {x : K}
    (hp : ∑ r, v r * w ^ (l.val * r.val) = x)
    (hm : ∑ r, v r * w ^ (l.val * (-r).val) = x)
    (s : ZMod 5) (hs : x = 0 ∨ s = 0)
    (hc : #{r | v r ≠ 0 ∧ r ≠ s} ≤ 1) :
    (∀ r, v r ≠ 0 → r = s) ∧ v s * w ^ (l.val * s.val) = x := by
  let e (r : ZMod 5) := w ^ (l.val * r.val)
  have hz : ∑ r, v r * (e r * e (-s) - e (-r) * e s) = 0 := by
    simp only [mul_sub, ← mul_assoc, sum_sub_distrib, ← Finset.sum_mul, e, hp, hm]
    rcases hs with h | h <;> simp [h]
  have he (r) (hr : v r ≠ 0) : r = s := by
    by_contra h
    rw [sum_eq_single_of_mem r (mem_univ _)] at hz
    · exact (mul_ne_zero hr (det_ne hw hl h)) hz
    intro i _ hi
    by_cases hi' : i = s
    · simp [hi', mul_comm]
    have hv : v i = 0 := by
      by_contra hn
      exact hi (card_le_one_iff.mp hc (mem_filter.mpr ⟨mem_univ _, hn, hi'⟩)
        (mem_filter.mpr ⟨mem_univ _, hr, h⟩))
    rw [hv, zero_mul]
  refine ⟨he, ?_⟩
  rw [← hp, sum_eq_single_of_mem s (mem_univ _)]
  exact fun i _ hi => mul_eq_zero_of_left (by_contra fun h => hi (he i h)) _

omit [NeZero p] in
private theorem reflected (w : K) (B : ZMod 5 → ZMod p → K)
    (hsym : ∀ r j, B (-r) (-j) = B r j) (l : ZMod 5)
    {x : K} (he : ∀ j, ∑ r : ZMod 5, B r j * w ^ (l.val * r.val) = x) (j : ZMod p) :
    ∑ r : ZMod 5, B r j * w ^ (l.val * (-r).val) = x := by
  rw [← he (-j)]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun r => ?_
  rw [Equiv.neg_apply, hsym]

private theorem off_support (v : ZMod 5 → K) (s : ZMod 5)
    (hc : weight v ≤ 2) (hs : v s ≠ 0 ∨ weight v ≤ 1) :
    #{r | v r ≠ 0 ∧ r ≠ s} ≤ 1 := by
  have hsub : ({r | v r ≠ 0 ∧ r ≠ s} : Finset (ZMod 5)) ⊆
      ({r | v r ≠ 0} : Finset (ZMod 5)).erase s :=
    fun r hr => mem_erase.mpr ⟨(mem_filter.mp hr).2.2,
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hr).2.1⟩⟩
  refine (card_le_card hsub).trans ?_
  rcases hs with h | h
  · have hm : s ∈ ({r | v r ≠ 0} : Finset (ZMod 5)) := mem_filter.mpr ⟨mem_univ _, h⟩
    rw [card_erase_of_mem hm]
    exact Nat.sub_le_iff_le_add.mpr hc
  exact (card_le_card (erase_subset _ _)).trans h

/-- Every nonzero frequency has positive width. -/
theorem positive (w : K) (hw : IsPrimitiveRoot w 5) (B : ZMod 5 → ZMod p → K)
    (A : ZMod 5 → ℕ)
    (hA : ∀ l, A l = width (fun j => ∑ r : ZMod 5, B r j * w ^ (l.val * r.val)))
    (hcol : ∀ j, weight (fun r => B r j) ≤ 2)
    (hsym : ∀ r j, B (-r) (-j) = B r j)
    (l : ZMod 5) (hl : l ≠ 0) (hpos : ∃ r j, B r j ≠ 0) :
    0 < A l := by
  obtain ⟨r, j, hr⟩ := hpos
  by_contra! h
  have hp := (width_zero_iff _).mp ((hA l).symm.trans (Nat.eq_zero_of_le_zero h))
  have hm := reflected w B hsym l hp
  have he := column hw hl (fun i => B i j) (hp j) (hm j) r (Or.inl rfl)
    (off_support _ _ (hcol j) (Or.inl hr))
  exact (mul_ne_zero hr (pow_ne_zero _ (hw.ne_zero (by decide)))) he.2

variable [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] [CharP K p] in
/-- If each mode has width below p, the zero row sums to zero. -/
private theorem zero_row_sum (w : K) (hw : IsPrimitiveRoot w 5)
    (B : ZMod 5 → ZMod p → K) (A : ZMod 5 → ℕ)
    (hA : ∀ l, A l = width (fun j => ∑ r : ZMod 5, B r j * w ^ (l.val * r.val)))
    (ha : ∀ i, A i < p) : ∑ j, B 0 j = 0 := by
  have h5 : ((5 : ℕ) : K) ≠ 0 := hw.neZero'.out
  have hdiv := ThreePrime.combination hw h5 B A
    (fun l => (width_le_iff _ _).mp (hA l).symm.le)
    (fun r => if r = 0 then 1 else 0) (p-1) (fun l hl => by have := ha l; omega)
  have hroot : X - C (1 : K) ∣ poly (B 0) := by
    simpa [show p - (p - 1) = 1 by have := NeZero.pos p; omega, ite_mul] using hdiv
  have he : (poly (B 0)).eval 1 = 0 := dvd_iff_isRoot.mp hroot
  simpa [poly, eval_finsetSum] using he

/-- A nonzero frequency of width one leaves either a singleton in row zero
or a pair entirely outside row zero in every column. If all frequencies
have width below p, only pairs are possible. -/
theorem constant (w : K) (hw : IsPrimitiveRoot w 5) (B : ZMod 5 → ZMod p → K)
    (A : ZMod 5 → ℕ)
    (hA : ∀ l, A l = width (fun j => ∑ r : ZMod 5, B r j * w ^ (l.val * r.val)))
    (hcol : ∀ j, weight (fun r => B r j) ≤ 2)
    (hsym : ∀ r j, B (-r) (-j) = B r j)
    (hrow : ∀ r, weight (B r) ≤ p / 2)
    (l : ZMod 5) (hl : l ≠ 0) (ha : A l = 1) :
    (∀ j, B 0 j ≠ 0 → weight (fun r => B r j) = 1) ∧
    (∀ j, B 0 j = 0 → weight (fun r => B r j) = 2) ∧
    ((∀ i, A i < p) → ∀ j, B 0 j = 0) := by
  obtain ⟨x, hx, hp⟩ := (width_one_iff _).mp ((hA l).symm.trans ha)
  have hm := reflected w B hsym l hp
  have he (j) (h : B 0 j ≠ 0 ∨ weight (fun r => B r j) ≤ 1) :
      (∀ r, B r j ≠ 0 → r = 0) ∧ B 0 j = x := by
    simpa using column hw hl (fun i => B i j) (hp j) (hm j) 0 (Or.inr rfl)
      (off_support _ _ (hcol j) h)
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    apply card_eq_one.mpr
    refine ⟨0, ?_⟩
    ext r
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨(he j (Or.inl hj)).1 r, fun h => h ▸ hj⟩
  · intro j hj
    by_contra hn
    have := hcol j
    exact hx ((he j (Or.inr (by omega))).2.symm.trans hj)
  intro hsmall j
  have hsum := zero_row_sum w hw B A hA hsmall
  let S : Finset (ZMod p) := {i | B 0 i ≠ 0}
  have hzero : (S.card : K) * x = 0 := by
    rw [← nsmul_eq_mul, ← sum_const]
    calc
      _ = ∑ i ∈ S, B 0 i := sum_congr rfl fun i hi =>
        (he i (Or.inl (mem_filter.mp hi).2)).2.symm
      _ = ∑ i, B 0 i := sum_subset (subset_univ S) fun i _ hi => by simpa [S] using hi
      _ = 0 := hsum
  have hd := (CharP.cast_eq_zero_iff K p S.card).mp ((mul_eq_zero.mp hzero).resolve_right hx)
  by_contra hn
  have hpos : 0 < S.card := card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hn⟩⟩
  exact (Nat.le_of_dvd hpos hd).not_gt (lt_of_le_of_lt (hrow 0) (Nat.div_lt_self (NeZero.pos _) (by decide)))

end A36.FiveRows
