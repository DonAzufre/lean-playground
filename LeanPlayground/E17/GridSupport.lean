module

public import LeanPlayground.E17.GridBase
public import LeanPlayground.E17.GridTable

/-!
# Every locally refined plan respects the finite support table

For a null outcome, each pair of occupied columns agrees at some site.
Singleton supports suffice to verify these leaves by union closure.
For a Bell outcome, choose the first pair of columns. The other pair
swaps their first symbols, second symbols, or both.
-/
@[expose] public noncomputable section
namespace E17.Grid

private def pt (x : G) : ℕ := 2 ^ idx x

private theorem pt_lt (x : G) : pt x < 512 :=
  Nat.pow_lt_pow_right (by decide : 1 < 2) (idx_lt x)

private theorem pair_mask {p : W} {x y : G} (h : ∀ z, p z ≠ 0 ↔ z = x ∨ z = y) :
    mask p = pt x ||| pt y := by
  apply mask_ext (Nat.or_lt_two_pow (n := 9) (pt_lt x) (pt_lt y))
  intro z
  rw [h]
  simp only [pt, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
    decide_eq_true_eq, idx_injective.eq_iff]
  exact or_congr eq_comm eq_comm

private theorem same_check : ∀ x y : G, x.1 = y.1 ∨ x.2 = y.2 → ok (pt x) (pt y) := by
  decide +kernel

private theorem pair_check : ∀ x y : G, x.1 ≠ y.1 → x.2 ≠ y.2 →
    ok (pt x ||| pt (x.1,y.2)) (pt y ||| pt (y.1,x.2)) ∧
    ok (pt x ||| pt (y.1,x.2)) (pt y ||| pt (x.1,y.2)) ∧
    ok (pt x ||| pt y) (pt y ||| pt x) := by
  decide +kernel

private theorem pair_support {p q : W} (h : Pair p q) : ok (mask p) (mask q) := by
  obtain ⟨x,x',y,y',hne,_,hp,hq,h₁,h₂,hs,ht,_⟩ := h
  rw [pair_mask hp, pair_mask hq]
  obtain ⟨a,b,c⟩ := pair_check x y h₁ h₂
  rcases hs with ⟨u,v⟩ | ⟨u,v⟩ <;> rcases ht with ⟨w,z⟩ | ⟨w,z⟩
  · exact (hne (Prod.ext u w)).elim
  · rw [show x' = (x.1,y.2) from Prod.ext u.symm z.symm,
        show y' = (y.1,x.2) from Prod.ext v.symm w.symm]
    exact a
  · rw [show x' = (y.1,x.2) from Prod.ext v.symm w.symm,
        show y' = (x.1,y.2) from Prod.ext u.symm z.symm]
    exact b
  · rw [show x' = y from Prod.ext v.symm z.symm, show y' = x from Prod.ext u.symm w.symm]
    exact c

private theorem support_union {b : ℕ} (hb : b < 512) (p : W)
    (hf : ∀ x : G, p x ≠ 0 → ok b (pt x)) : ok b (mask p) := by
  unfold mask
  generalize (Finset.univ : Finset G).toList = xs
  induction xs with
  | nil => exact ok_swap (ok_zero b hb)
  | cons x xs ih =>
    rw [collectMask]
    split
    · rename_i hx
      exact ok_union (hf x hx) ih
    · rw [Nat.zero_or]
      exact ih

private theorem null_support {p q : W} (h : Null p q) : ok (mask p) (mask q) := by
  apply ok_swap
  refine support_union (mask_lt q) p fun x hx => ok_swap ?_
  exact support_union (pt_lt x) q (fun y hy => same_check x y (h x y hx hy))

theorem Plan.support {p q : W} (h : Plan p q) : ok (mask p) (mask q) := by
  induction h with
  | leaf _ _ h => exact h.elim null_support pair_support
  | left h g ih ig =>
    rw [mask_add h.nonneg.1 g.nonneg.1]
    exact ok_swap (ok_union (ok_swap ih) (ok_swap ig))
  | right h g ih ig =>
    rw [mask_add h.nonneg.2 g.nonneg.2]
    exact ok_union ih ig

end E17.Grid
