module

public import LeanPlayground.A36.FiveRows.Width
public import LeanPlayground.A36.FiveThree.Single

/-! # Sorting the pair of nontrivial widths

The reduction retains reflection, so the two frequencies in each
opposite pair have the same width. Squaring the primitive fifth root
exchanges the pairs without changing any entry of the original grid.
-/

@[expose] public section

namespace A36.FiveRows

open Finset FiveThree

theorem sort {K : Type} [Field K] {p : ℕ} [NeZero p] [Fact p.Prime] [CharP K p] (hp : 2 < p) (w : K) (hw : IsPrimitiveRoot w 5)
    (B : ZMod 5 → ZMod p → K) (hsym : ∀ r j, B (-r) (-j) = B r j)
    (hsum : ∑ l : ZMod 5, width (fun j => ∑ r : ZMod 5, B r j * w ^ (l.val * r.val)) ≤ 2 * p) :
    ∃ (u : K) (a b c : ℕ), IsPrimitiveRoot u 5 ∧ (u = w ∨ u = w ^ 2) ∧ (a = 0 ∨ Odd a) ∧ a+2*b+2*c ≤ 2 * p ∧
      c ≤ b ∧ max a b ≤ p ∧ ∀ l : ZMod 5,
        (if l = 0 then a else if l = 1 ∨ l = 4 then b else c) =
          width (fun j => ∑ r : ZMod 5, B r j * u ^ (l.val * r.val)) := by
  let f (l : ZMod 5) (j : ZMod p) := ∑ r : ZMod 5, B r j * w ^ (l.val * r.val)
  let A (l : ZMod 5) := width (f l)
  have hs (l : ZMod 5) (j : ZMod p) : f (-l) (-j) = f l j := by
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun r => ?_
    simp only [Equiv.neg_apply, ← chi_mul hw, neg_mul, mul_neg]
    rw [show B r (-j) = B (-r) j by simpa using hsym (-r) j]
  have he (l : ZMod 5) : A (-l) = A l := by
    rw [show A (-l) = width (f (-l)) from rfl, ← width_neg]
    simp only [hs]
    rfl
  have ha : A 0 = 0 ∨ Odd (A 0) :=
    width_odd hp (f 0) fun j => by simpa only [neg_zero] using hs 0 j
  change ∑ l, A l ≤ 2 * p at hsum
  rw [show (univ : Finset (ZMod 5)) = {0, 1, -1, 2, -2} by decide,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_pair (by decide), he, he] at hsum
  have hcases : ∀ l : ZMod 5, l = 0 ∨ l = 1 ∨ l = 2 ∨ l = -2 ∨ l = -1 := by decide
  have hle (l : ZMod 5) : A l ≤ p := width_le _
  rcases le_total (A 2) (A 1) with h|h
  · refine ⟨w, A 0, A 1, A 2, hw, Or.inl rfl, ha, by omega, h, max_le (hle _) (hle _), ?_⟩
    intro l
    change _ = A l
    rcases hcases l with rfl | rfl | rfl | rfl | rfl <;>
      simp +decide [he]
  · refine ⟨w ^ 2, A 0, A 2, A 1, hw.pow_of_coprime 2 (by decide), Or.inr rfl, ha, by omega,
      h, max_le (hle _) (hle _), ?_⟩
    intro l
    have hh (r : ZMod 5) : (w ^ 2) ^ (l.val * r.val) = w ^ ((2 * l).val * r.val) := by
      rw [← pow_mul, ← Nat.mul_assoc, pow_mul w (2 * l.val), pow_mul w (2 * l).val]
      have h2 : w ^ (2 * l).val = w ^ (2 * l.val) := chi_mul hw 2 l
      rw [h2]
    simp_rw [hh]
    change _ = A (2*l)
    rcases hcases l with rfl | rfl | rfl | rfl | rfl <;>
      simp +decide [mul_neg, show (2 * 2 : ZMod 5) = -1 by decide,
        he]
end A36.FiveRows
