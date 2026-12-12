module

public import LeanPlayground.A36.HalfRank.Box
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Height bounds for boxes and weighted sums

Only the filtration rules for products and finite sums enter these estimates.
The coefficient bound and the bound on the number of monomials each cost
one extra `H` in the filtration.
-/

@[expose] public section

namespace A36.HalfRank

open Finset

variable (B : ℕ → Set ℂ) (hmono : Monotone B)
  (h1 : 1 ∈ B 1) (hneg : -1 ∈ B 1)
  (hm : ∀ {i j : ℕ} {x y : ℂ}, x ∈ B i → y ∈ B j → x * y ∈ B (i+j))
  (hs : ∀ {ι : Type} [Fintype ι] {i j : ℕ} {f : ι → ℂ}, Fintype.card ι ≤ 2^j →
    (∀ k, f k ∈ B i) → (∑ k, f k) ∈ B (i+j))
  {ι : Type} [Fintype ι] [DecidableEq ι] {H : ℕ}
  (x : ι → ℂ) (hx : ∀ i, x i ∈ B 1)

include hmono h1 hm hx

private theorem monomial_bound {L : ℕ} (b : ι → ℕ) (hb : ∀ i, b i ≤ L) :
    (∏ i, x i ^ b i) ∈ B (1 + Fintype.card ι * (1 + L)) := by
  have hp (i : ι) (n : ℕ) : x i ^ n ∈ B (1 + n) := by
    induction n with
    | zero => simpa using h1
    | succ n ih =>
      rw [pow_succ, ← Nat.add_assoc]
      exact hm ih (hx i)
  suffices h : ∀ s : Finset ι, (∏ i ∈ s, x i ^ b i) ∈ B (1 + s.card * (1 + L)) by
    simpa using h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using h1
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, Nat.add_mul, one_mul,
      ← Nat.add_assoc, mul_comm (x i ^ b i)]
    exact hm ih (hmono (Nat.add_le_add_left (hb i) 1) (hp i _))

include hs

private theorem box_bound (he : H ^ Fintype.card ι ≤ 2 ^ H)
    (z : ℂ) (hz : z ∈ box x H) :
    z ∈ B (1 + H + (1 + Fintype.card ι * (1 + H)) + H) := by
  obtain ⟨a, ha, rfl⟩ := hz
  refine hs (by simpa using he) fun e => hm ?_
    (monomial_bound B hmono h1 hm x hx (fun i => (e i).val) (fun i => (e i).isLt.le))
  have h := hs (i := 1) (j := H) (f := fun _ : Fin (a e) => (1 : ℂ))
    (by simpa using (ha e).le) (fun _ => h1)
  simpa using h

include hneg

/-- The difference of any two box values has height linear in the side length. -/
theorem box_sub (hH : 0 < H) (he : H ^ Fintype.card ι ≤ 2 ^ H)
    (z w : ℂ) (hz : z ∈ box x H) (hw : w ∈ box x H) :
    z - w ∈ B ((2 * Fintype.card ι + 10) * H) := by
  let r := 1 + H + (1 + Fintype.card ι * (1 + H)) + H
  have hz' : z ∈ B (1 + r) := hmono (Nat.le_add_left _ _)
    (box_bound B hmono h1 hm hs x hx he z hz)
  have hw' : -w ∈ B (1 + r) := by
    simpa only [neg_one_mul] using hm hneg (box_bound B hmono h1 hm hs x hx he w hw)
  have hh := hs (i := 1 + r) (j := 1) (f := fun t : Fin 2 => if t = 0 then z else -w)
    (by simp) (fun t => by split <;> assumption)
  refine hmono (show 1 + r + 1 ≤ (2 * Fintype.card ι + 10) * H from ?_) ?_
  · unfold r
    linarith [Nat.mul_le_mul_left (Fintype.card ι) (show 1 ≤ H from hH)]
  · simpa [Fin.sum_univ_two, sub_eq_add_neg] using hh

/-- A sum of differences weighted by bounded monomials also has a linear
height bound, now in terms of the larger exponent bound `L`. -/
theorem box_sum_sub {μ : Type} [Fintype μ] (hH : 0 < H)
    (he : H ^ Fintype.card ι ≤ 2 ^ H) (hμ : Fintype.card μ ≤ 2 ^ H)
    (z w : μ → ℂ) (hz : ∀ j, z j ∈ box x H) (hw : ∀ j, w j ∈ box x H)
    {L : ℕ} (hL : H ≤ L) (b : μ → ι → ℕ) (hb : ∀ j i, b j i ≤ L) :
    (∑ j, (z j - w j) * ∏ i, x i ^ b j i) ∈ B ((4 * Fintype.card ι + 20) * L) := by
  refine hmono ?_ (hs hμ fun j => hm
    (box_sub B hmono h1 hneg hm hs x hx hH he (z j) (w j) (hz j) (hw j))
    (monomial_bound B hmono h1 hm x hx (b j) (hb j)))
  linarith [Nat.mul_le_mul_left (Fintype.card ι) hL,
    Nat.mul_le_mul_left (Fintype.card ι) (show 1 ≤ L from hH.trans_le hL)]

end A36.HalfRank
