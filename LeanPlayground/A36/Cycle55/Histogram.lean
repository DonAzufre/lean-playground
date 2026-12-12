module

public import LeanPlayground.A36.ZeroRatio

/-! # Counting the sixteen possible column supports

At most two of the five rows occur in any column. Reflection identifies
six pairs of supports. Thus ten multiplicities determine every count
depending only on a single column's support.
-/

@[expose] public section

namespace A36.Cycle55

open Finset

structure Histogram where
  e : ℕ
  u : ℕ
  v : ℕ
  w : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  t : ℕ
  i : ℕ
  j : ℕ

def Histogram.count (H : Histogram) (P : Finset (ZMod 5) → Prop) [DecidablePred P] : ℕ :=
  (if P ∅ then H.e else 0) +
  (if P {0} then H.u else 0) +
  (if P {1} then H.v else 0) +
  (if P {4} then H.v else 0) +
  (if P {2} then H.w else 0) +
  (if P {3} then H.w else 0) +
  (if P {0, 1} then H.x else 0) +
  (if P {0, 4} then H.x else 0) +
  (if P {0, 2} then H.y else 0) +
  (if P {0, 3} then H.y else 0) +
  (if P {1, 2} then H.z else 0) +
  (if P {3, 4} then H.z else 0) +
  (if P {1, 3} then H.t else 0) +
  (if P {2, 4} then H.t else 0) +
  (if P {1, 4} then H.i else 0) +
  (if P {2, 3} then H.j else 0)

private def types : Finset (Finset (ZMod 5)) :=
  {∅, {0}, {1}, {4}, {2}, {3}, {0, 1}, {0, 4}, {0, 2}, {0, 3}, {1, 2}, {3, 4}, {1, 3}, {2, 4}, {1, 4}, {2, 3}}

private theorem covers : ∀ U : Finset (ZMod 5), #U ≤ 2 → U ∈ types := by
  decide +kernel

variable {p : ℕ} [NeZero p] (S : ZMod p → Finset (ZMod 5))

private def mult (U : Finset (ZMod 5)) : ℕ := #{j | S j = U}

private theorem expand (hcol : ∀ j, #(S j) ≤ 2) (P : Finset (ZMod 5) → Prop)
    [DecidablePred P] :
    #{j | P (S j)} = ∑ U ∈ types, if P U then mult S U else 0 := by
  rw [card_filter, ← sum_fiberwise_of_maps_to (s := univ) (t := types) (g := S)
    (fun j _ => covers _ (hcol j))]
  refine sum_congr rfl fun U _ => ?_
  have h : (∑ j with S j = U, if P (S j) then 1 else 0 : ℕ) =
      ∑ j with S j = U, if P U then 1 else 0 := by
    refine sum_congr rfl fun j hj => ?_
    rw [(mem_filter.mp hj).2]
  rw [h, sum_ite_irrel]
  simp only [mult, sum_const, smul_eq_mul, mul_one, mul_zero]

variable (hsym : ∀ r j, -r ∈ S (-j) ↔ r ∈ S j)

include hsym

omit [NeZero p] in
private theorem reflected {U V : Finset (ZMod 5)} (h : ∀ r, -r ∈ V ↔ r ∈ U)
    (j : ZMod p) : S (-j) = V ↔ S j = U := by
  constructor
  · intro hj
    ext r
    rw [← hsym, hj, h]
  · intro hj
    ext r
    have he := hsym (-r) j
    rw [hj] at he
    simpa only [neg_neg] using he.trans (h (-r)).symm

private theorem pair_count (U V : Finset (ZMod 5)) (h : ∀ r, -r ∈ V ↔ r ∈ U) :
    mult S U = mult S V := by
  unfold mult
  rw [card_filter, card_filter]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun j => ?_
  simp only [Equiv.neg_apply, reflected S hsym h j]

private theorem even_count (hp : Odd p) (U : Finset (ZMod 5)) (h : ∀ r, -r ∈ U ↔ r ∈ U)
    (hne : (∅ : Finset (ZMod 5)) ≠ U) (h0 : S 0 = ∅) : Even (mult S U) := by
  rw [mult, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]
  rw [symmetric_filter_parity hp _ (reflected S hsym h), h0, ite_eq_right hne]

/-- All column counts are recovered from the same ten numbers. If column zero
is empty, reflection pairs the occurrences of each nonempty fixed type. -/
theorem histogram (hcol : ∀ j, #(S j) ≤ 2) (hp : Odd p := by decide) :
    ∃ H : Histogram, (∀ (P : Finset (ZMod 5) → Prop) [DecidablePred P],
      #{j | P (S j)} = H.count P) ∧ (S 0 = ∅ → Even H.i ∧ Even H.j) := by
  refine ⟨⟨mult S ∅, mult S {0}, mult S {1}, mult S {2},
    mult S {0, 1}, mult S {0, 2}, mult S {1, 2}, mult S {1, 3}, mult S {1, 4}, mult S {2, 3}⟩, ?_, ?_⟩
  · intro P _
    rw [expand S hcol, types]
    repeat' rw [sum_insert (by decide)]
    simp only [sum_singleton, Histogram.count, ← add_assoc]
    rw [pair_count S hsym {4} {1} (by decide),
      pair_count S hsym {3} {2} (by decide),
      pair_count S hsym {0, 4} {0, 1} (by decide),
      pair_count S hsym {0, 3} {0, 2} (by decide),
      pair_count S hsym {3, 4} {1, 2} (by decide),
      pair_count S hsym {2, 4} {1, 3} (by decide)]
  · exact fun h0 => ⟨even_count S hsym hp {1, 4} (by decide) (by decide) h0,
      even_count S hsym hp {2, 3} (by decide) (by decide) h0⟩

end A36.Cycle55
