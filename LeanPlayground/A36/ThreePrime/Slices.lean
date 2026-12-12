module

public import LeanPlayground.A36.ThreePrime.Leading
public import LeanPlayground.A36.ThreePrime.Count
public import LeanPlayground.A36.ThreePrime.Grid

/-! # Counting frequency slices in rectangular coordinates

On a cycle of length `3m` with `3 ∤ m`, a top support contains at most
one point in each triple. The Fourier support therefore has size at most
`m`. Reflection pairs its two nontrivial slices.
-/

@[expose] public section

namespace A36.ThreePrime
open Finset IsLocalRing

variable {m : ℕ} [NeZero m]

/-- The same two roots give the Fourier kernel for every input vector. -/
theorem grid_reducedDFT {q : ℕ} [NeZero q] (hc : Nat.Coprime q m)
    (V : ValuationSubring ℂ) [CharZero (ResidueField V)] :
    ∃ (w u : ResidueField V), IsPrimitiveRoot w q ∧ IsPrimitiveRoot u m ∧
      ∀ (f : ZMod (q*m) → ResidueField V) (l : ZMod q) (i : ZMod m),
        reducedDFT V f (grid hc (l,i)) = ∑ j : ZMod m,
          (∑ r : ZMod q, f (grid hc (r,j)) * w ^ (l.val * r.val)) *
            u ^ (i.val * j.val) := by
  obtain ⟨x, y, hx, hy, hxy⟩ := grid_character hc
  obtain ⟨w, hw, hwr⟩ := root_lift V hx
  obtain ⟨u, hu, hur⟩ := root_lift V hy
  refine ⟨residue V w, residue V u, hwr, hur, fun f l i => ?_⟩
  have hK (i j : ZMod m) (r : ZMod q) :
      charLift V (grid hc (l,i) * grid hc (r,j)) =
        w ^ (l.val * r.val) * u ^ (i.val * j.val) := by
    apply V.subtype_injective
    rw [map_mul, map_pow, map_pow]
    change character (grid hc (l,i) * grid hc (r,j)) =
      (w : ℂ) ^ (l.val * r.val) * (u : ℂ) ^ (i.val * j.val)
    rw [hw, hu]
    exact hxy _ _
  unfold reducedDFT
  rw [← Equiv.sum_comp (grid hc), Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [hK, map_mul, map_pow, map_pow, mul_comm _ (f _), mul_assoc]

/-- Reflection preserves slice sizes. The total is the original support size. -/
theorem grid_weights {q : ℕ} [NeZero q] (hc : Nat.Coprime q m) (V : ValuationSubring ℂ)
    [CharZero (ResidueField V)] (f : ZMod (q*m) → ResidueField V)
    (hs : ∀ i, f (-i) = f i) (heq : weight f = weight (reducedDFT V f)) :
    (∀ l, weight (fun i => reducedDFT V f (grid hc (-l,i))) =
      weight (fun i => reducedDFT V f (grid hc (l,i)))) ∧
    (∑ l, weight (fun i => reducedDFT V f (grid hc (l,i)))) =
      weight (fun i => f (grid hc i)) := by
  classical
  let H (l : ZMod q) (i : ZMod m) := reducedDFT V f (grid hc (l,i))
  constructor
  · intro l
    refine weight_equiv _ _ (Equiv.neg _) fun i => ?_
    have hi : (-l, i) = - (l, -i) := by simp
    simp only [Equiv.neg_apply, hi, grid_neg, reducedDFT_even V f hs]
  · rw [weight_equiv _ f (grid hc) (fun _ => rfl), heq,
      ← weight_equiv (Function.uncurry H) (reducedDFT V f) (grid hc) (fun _ => rfl)]
    simp only [weight, card_filter, Fintype.sum_prod_type, Function.uncurry_apply_pair]
    rfl

/-- For any coprime factorization, the sizes of the frequency slices
are even under reflection, and their sum is the original support size. -/
theorem grid_slices_fixed {q : ℕ} [NeZero q] (hc : Nat.Coprime q m) (V : ValuationSubring ℂ)
    [CharZero (ResidueField V)] (f : ZMod (q*m) → ResidueField V)
    (hs : ∀ i, f (-i) = f i) (heq : weight f = weight (reducedDFT V f)) :
    ∃ (w u : ResidueField V), IsPrimitiveRoot w q ∧ IsPrimitiveRoot u m ∧
      (∀ l, weight (fun i => reducedDFT V f (grid hc (-l,i))) =
        weight (fun i => reducedDFT V f (grid hc (l,i)))) ∧
      (∑ l, weight (fun i => reducedDFT V f (grid hc (l,i)))) =
        weight (fun i => f (grid hc i)) ∧
      ∀ l : ZMod q, weight (fun i : ZMod m => ∑ j : ZMod m,
        (∑ r : ZMod q, f (grid hc (r,j)) * w ^ (l.val * r.val)) * u ^ (i.val * j.val)) =
        weight (fun i => reducedDFT V f (grid hc (l,i))) := by
  obtain ⟨w, u, hw, hu, h⟩ := grid_reducedDFT hc V
  obtain ⟨hsym, hsum⟩ := grid_weights hc V f hs heq
  refine ⟨w, u, hw, hu, hsym, hsum, fun l => ?_⟩
  simp_rw [h f l]

/-- For any coprime factorization, the sizes of the frequency slices
are even under reflection, and their sum is the original support size. -/
theorem grid_slices {q : ℕ} [NeZero q] (hc : Nat.Coprime q m) (V : ValuationSubring ℂ)
    [CharZero (ResidueField V)] (f : ZMod (q*m) → ResidueField V)
    (hs : ∀ i, f (-i) = f i) (heq : weight f = weight (reducedDFT V f)) :
    ∃ (w u : ResidueField V) (A : ZMod q → ℕ), IsPrimitiveRoot w q ∧ IsPrimitiveRoot u m ∧
      (∀ l, A (-l) = A l) ∧ (∑ l, A l) = weight (fun i => f (grid hc i)) ∧
      ∀ l : ZMod q, weight (fun i : ZMod m => ∑ j : ZMod m,
        (∑ r : ZMod q, f (grid hc (r,j)) * w ^ (l.val * r.val)) * u ^ (i.val * j.val)) =
        A l := by
  obtain ⟨w, u, hw, hu, hs, hsum, ht⟩ := grid_slices_fixed hc V f hs heq
  exact ⟨w, u, _, hw, hu, hs, hsum, ht⟩

theorem slices (hc : Nat.Coprime 3 m) (V : ValuationSubring ℂ)
    [CharZero (ResidueField V)] (f : ZMod (3*m) → ResidueField V)
    (hs : ∀ i, f (-i) = f i) (heq : weight f = weight (reducedDFT V f))
    (hcol : ∀ r s j, f (grid hc (r,j)) ≠ 0 → f (grid hc (s,j)) ≠ 0 → r = s) :
    ∃ (w u : ResidueField V) (a b : ℕ), IsPrimitiveRoot w 3 ∧ IsPrimitiveRoot u m ∧
      a + 2*b ≤ m ∧ ∀ l : ZMod 3, weight (fun i : ZMod m => ∑ j : ZMod m,
        (∑ r : ZMod 3, f (grid hc (r,j)) * w ^ (l.val * r.val)) * u ^ (i.val * j.val)) =
        if l = 0 then a else b := by
  obtain ⟨w, u, A, hw, hu, hsym, hsum, hf⟩ := grid_slices hc V f hs heq
  have h12 : A 2 = A 1 := by rw [show (2 : ZMod 3) = -1 by decide]; exact hsym 1
  refine ⟨w, u, A 0, A 1, hw, hu, ?_, ?_⟩
  · have hh := weight_le_of_col (fun r j => f (grid hc (r,j))) hcol
    change weight (fun i => f (grid hc i)) ≤ m at hh
    rw [← hsum, show (univ : Finset (ZMod 3)) = {0, 1, 2} by decide +kernel,
      sum_insert (by decide), sum_insert (by decide), sum_singleton, h12] at hh
    omega
  intro l
  rw [hf]
  have hl : l = 0 ∨ l = 1 ∨ l = 2 := (by decide : ∀ l : ZMod 3, l = 0 ∨ l = 1 ∨ l = 2) l
  rcases hl with rfl | rfl | rfl <;> simp [h12, show (2 : ZMod 3) ≠ 0 by decide]

end A36.ThreePrime
